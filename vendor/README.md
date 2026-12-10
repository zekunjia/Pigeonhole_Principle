# Third-party Lean sources

The following directories contain the imported source files and their upstream licenses. Each Lake configuration builds the selected modules.

| Directory | Upstream revision | License |
| --- | --- | --- |
| Foundation | [FormalizedFormalLogic/Foundation @ 1a233b4f9b1c](https://github.com/FormalizedFormalLogic/Foundation/tree/1a233b4f9b1ca44146563c55fa36c5567dd9fab9) | [Apache-2.0](Foundation/LICENSE) |
| PaperLib | [google-deepmind/formal-papers @ 91adefe64612](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886) | [Apache-2.0](PaperLib/LICENSE) |
| TauCeti | [TauCetiProject/TauCeti @ d91980bdc255](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | [Apache-2.0](TauCeti/LICENSE) |

The vendored `.lean` files and upstream license files are unmodified. Only the imported `lakefile.toml` files differ from their upstream versions: all pin Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; PaperLib uses the local TauCeti path; and unused dependencies, targets, drivers, and Lean options were removed. Foundation's library glob was also set to `Foundation.*`. Each modified configuration carries a change notice.

Code adapted into the project's own modules is documented separately in [Third-party source adaptations](../THIRD_PARTY_NOTICES.md), with the upstream declarations, local changes, and applicable license notices.
