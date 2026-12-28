# Verification records

Use [Bors_Sharp_audit.txt](Bors_Sharp_audit.txt) for the current project. Its Lean output includes the new extremal results and the global stellar statements. The file [Sharp.sha256](Sharp.sha256) lists the 61 verification inputs. It excludes generated local files, past reports and documentation.

From the root of the repository, check the inputs on Linux and repeat the build with

```bash
sha256sum -c verification/Sharp.sha256
bash scripts/verify_cmp.sh
```

On macOS the corresponding hash command is `shasum -a 256 -c verification/Sharp.sha256`. The build script requires Bash 4 or later. See [the build guide](../CMP.md) for all dependencies.

## Upload workflow

In this edition the workflow also imports prepared updates on the cmp-kinetic branch. That changes its digest relative to the original 27-page paper supplement. The other 60 verification inputs are identical. The hashes in this directory refer to this repository version.

## Earlier versions

The [global](Bors_Global_audit.txt) and [initial CMP](Bors_CMP_audit.txt) reports are retained as historical records. Their source hashes belong to those versions. The global report's prose counts omitted two explicitly written lemmas marked `@[simp]` in GlobalMass.lean. Including them gives 61 additions and 170 explicitly written public theorems at that stage. Both were already present in the 281 audited declarations. The current report uses the full Lean inventory.

The local audit covers the formal declarations. The authors' numerical examples, the general equality case for nonsmooth occupations and the remaining unformalized arguments in the paper require separate review.
