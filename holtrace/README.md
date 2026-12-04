# Re-checking the development with HOLTrace

[HOLTrace](https://holtrace.cr.yp.to/) (D. J. Bernstein) records a trace of every primitive inference of a HOL
Light session and checks traces independently. This directory re-checks the whole development and its audit, from
HOL Light's core through the Multivariate library to every file in `src/` and `audit/`, in two ways:

1. **HOLTrace's C checker** (`holtrace-verify`). It is written independently of HOL Light and verifies every
   inference in the trace.
2. **A replay through HOL Light's own kernel**, in a fresh session where the library (Multivariate up to
   `moretop.ml`) has been loaded first.
   - The replay *matches* every constant of the trace that already exists in the session. For each one, the kernel
     checks that the trace's definition is alpha-equivalent to the session's.
   - So the restored `WILD_SPHERE_EXISTS` (see `audit/README.md`), whose statement has only constants of the
     library, is a theorem about exactly the library's notions. The constants of the development are created
     from the trace.

Tracing uses HOLTrace's `hashtt` variant, which makes tracing much faster by changing HOL Light's kernel to
precompute hashes. The replay uses a second copy of HOL Light with HOLTrace's plain install. That copy's kernel
files are those of your HOL Light; HOLTrace only adds its files `holtrace_save.ml` and `holtrace_restore.ml`. So
the replay does not depend on the `hashtt` changes.

## Files

- `run_holtrace.sh HOL_LIGHT_DIR WORK_DIR` (run from the repository root) does everything:
  1. downloads HOLTrace 20261122, checks its SHA-256 and builds the C checker;
  2. installs HOLTrace into two copies of your HOL Light, one with the `hashtt` speed-up for tracing and one plain
     for the replay (your HOL Light is not modified);
  3. traces the development and the audit;
  4. runs the C checker;
  5. replays the trace.
- `trace.ml` is the tracing session. It loads the library, `make.ml` and `audit/make.ml`, names every theorem
  bound in the session and the main theorems, and stops tracing.
- `replay.ml` is the replay session, described above. It then checks that each of the main theorems has no
  hypotheses and concludes exactly its statement, written out in the file, and compares names.

## Requirements and resources

- A built HOL Light, with the `ocaml-hol` toplevel and camlp5. We used HOL Light commit `7356947b` (2026-12-02)
  with OCaml 4.14.1. For OCaml older than 5.2, which lacks `Dynarray`, HOLTrace's installer adds a minimal
  `Dynarray` to the copies.
- Also gcc, make, python3, rsync and curl. The C checker is built with a seccomp sandbox if libseccomp is
  installed, and without it otherwise.
- Measured on one core of our machine:

  | step | time | peak memory |
  |---|---|---|
  | tracing (core, Multivariate up to `moretop.ml`, the development, the audit) | 97 min | 28 GiB |
  | C checker | 26 s | 9.5 GiB |
  | kernel replay (21 min to load the library, then 55 min for the trace) | 77 min | 18 GiB |

  The trace file, as written by `holtrace-save` and not pruned, takes about 1.6 GB of disk.
- `HOLLIGHT_USE_MODULE` must not be set. The copies' sources, which include HOLTrace, have to be loaded instead of
  the precompiled library, so HOL Light is started with `ocaml-hol -init hol.ml`, not through `hol.sh`.
- Tracing cannot be combined with checkpointing, so the trace always starts from a fresh session.

## Results of our run

We ran `run_holtrace.sh` on a copy of this repository, with HOL Light `7356947b` and OCaml 4.14.1.

- **Trace:** 1,554,067,583 bytes as written by `holtrace-save` (we did not prune it). Tracing took 97 min of CPU
  time: 73 min for HOL Light's core and the library, and 23 min for the development and the audit. 21,025
  theorems were named: every theorem bound in the session, including the main theorems. No naming failed.
- **C checker:**

  ```
  verified 1554067583 bytes, 206165370 lines, 338803 types, 90650677 terms, 57577432 infs, 57577432 thms, 25 typedefs
  ```

- **Kernel replay.**
  - All 57,577,432 inferences were replayed.
  - 830 constants were matched (definitions checked against the session): all the constants of the library. The
    101 constants of the development were created from the trace.
  - The 3 axioms and 25 type definitions of the trace matched the session's, so the axioms stayed HOL Light's
    three throughout.
  - Each main theorem was restored with no hypotheses, concluding exactly its statement in `replay.ml`:

  ```
  RESTORED_CHECK WILD_SPHERE_EXISTS hyps=0 concl_as_stated=true
  RESTORED_CHECK WILD_EMBEDDING_EXISTS hyps=0 concl_as_stated=true
  RESTORED_CHECK THEOREM_5_12 hyps=0 concl_as_stated=true
  RESTORED_CHECK THEOREM_2_6 hyps=0 concl_as_stated=true
  RESTORED_CHECK THEOREM_3_10 hyps=0 concl_as_stated=true
  RESTORED_CHECK THEOREM_3_11 hyps=0 concl_as_stated=true
  RESTORED_CHECK THEOREM_3_12 hyps=0 concl_as_stated=true
  RESTORED_CHECK THEOREM_4_3 hyps=0 concl_as_stated=true
  RESTORED_CHECK THEOREM_5_11 hyps=0 concl_as_stated=true
  ```

- **Names.** The replay session's theorem list was compared with the restored names: 2,975 identical, 6 different,
  0 absent.
  - The 6 are `dist`, `DIST_SYM`, `DIST_REFL`, `DIST_EQ_0`, `DIST_TRIANGLE` and `DIST_TRIANGLE_LE`. HOL Light
    binds each of these names twice: once in `realax.ml`, and again in `Multivariate/vectors.ml`.
  - So the name means different theorems at different points of a session. This is also why `replay.ml` passes
    an empty list as the restore's list of previously known theorems and compares names separately.
