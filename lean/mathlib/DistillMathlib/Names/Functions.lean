import Distill.Engine
import Mathlib.Data.Set.Function

/-!
# Names for functions

Hammack, *Book of Proof*, chapter 12.
-/

attribute [distill_name injective] Function.Injective
attribute [distill_name surjective] Function.Surjective
attribute [distill_name bijective] Function.Bijective
attribute [distill_name composition, distill_latex "#1 \\circ #2"] Function.comp
attribute [distill_name identity function] id
attribute [distill_name left inverse] Function.LeftInverse
attribute [distill_name right inverse] Function.RightInverse
attribute [distill_name involution] Function.Involutive
attribute [distill_name image, distill_unfold Membership.mem] Set.image
attribute [distill_name preimage, distill_unfold Membership.mem] Set.preimage
attribute [distill_name range, distill_unfold Membership.mem] Set.range

attribute [distill_name function extensionality, distill_ext] funext
