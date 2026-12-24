module
public import DCH.Unified.Merger.DisjointCore.Graph

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine DCH.Unified.JoinDelete

def siteHop (back : Bool) (ids : List ℕ) (i : ℕ) :=
  if back then prev ids i else next ids i

/-- The budget counts visited headers, including the matching one.
Every step uses the same directional field in the same linked archive. -/
inductive SiteReach (A : Bool → List SiteData) (back : Bool) (goal : SiteData) :
    Word → ℕ → Prop
  | here {k : ℕ} : SiteReach A back goal (.ptr goal.addr) (k+1)
  | step {k : ℕ} (b : Bool) (i : ℕ) (hi : i < (A b).length)
      (tail : SiteReach A back goal (siteHop back ((A b).map SiteData.addr) i) k) :
      SiteReach A back goal (.ptr (A b)[i].addr) (k+1)

/-- Resolve the contact either by an adjacent archive cursor or through
the destination's owner index. The latter stores a direct pointer in
`OwnerSlots` in the mounted graph. -/
def Data.discoverable (x : Data) (b : Bool) (v : Loc) (site : SiteData) : Prop :=
  (∀ pre post lo hi, x.lane b = pre ++ lo :: v :: hi :: post →
    ∃ back, SiteReach x.archive back site (optPtr lo.incident) 24 ∨
      SiteReach x.archive back site (optPtr hi.incident) 24) ∨
  (x.Unanchored ∧ ∃ o ∈ site.owner, v = o.left ∨ v = o.right)

end DCH.Unified.Merger.DisjointCore
