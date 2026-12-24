module

public import DCH.Merger.ExchangeRecords
public import DCH.Merger.ReestablishBalancedBudget
import Mathlib.Tactic

/-! Changing the interpretation of the two streams preserves selection
identities. The complete paired reserve cannot increase on a role change. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

def names (xs : List (Record table T G)) : Finset (PointCertificate S T G) :=
  (xs.flatMap (fun r => r.lo.names)).toFinset

theorem names_append (xs ys : List (Record table T G)) :
    names (xs++ys)=names xs∪names ys := by simp [names]

theorem names_active (xs : List (Record table T G)) : names (xs.map Record.active)=names xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    change names ([r.active]++xs.map Record.active)=names ([r]++xs)
    rw [names_append,names_append,ih]
    rfl

theorem names_stored {a b : P} (s : HeldSites table a b) :
    names (stored s)∪b.names.toFinset=s.ends.biUnion (fun z => z.names.toFinset) := by
  induction s with
  | done => simp [stored,names,HeldSites.ends]
  | @step a b c cell tail ih =>
    change names ([⟨a,b,cell⟩]++stored tail)∪c.names.toFinset=_
    rw [names_append,Finset.union_assoc,ih,HeldSites.ends,Finset.biUnion_insert]
    simp [names]

theorem names_outside {bs : List (SiteBand S T G)} (r : Opposite (K:=K) other bs) :
    names (outside r)=r.selections := by
  induction r with
  | done => simp [outside,names,Opposite.selections,Opposite.ends]
  | forward _ _ _ ih => exact ih
  | reverse i j a b l h cells tail ih =>
    have saved := names_stored cells
    simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty] at saved
    rw [outside,names_append,ih,saved]
    simp [Opposite.selections,Opposite.ends,SiteEnd.names,Finset.union_biUnion]

private theorem cert_names (a : P) : siteCert a=a.names := by cases a <;> rfl

theorem names_inside {a b : P} (s : Sites table a b) :
    names (inside s)∪b.names.toFinset=s.certs := by
  induction s with
  | done => simp [Sites.certs,Sites.records,cert_names,inside,names]
  | @step a b c cell tail ih =>
    have certs : (Sites.step cell tail).certs=a.names.toFinset∪tail.certs := by
      simp only [Sites.certs,Sites.records,List.flatMap_cons,cert_names,List.toFinset_append]
    rw [certs]
    cases cell with
    | forward p q arc =>
      change names ([⟨a,b,.payload arc⟩]++inside tail)∪c.names.toFinset=_
      rw [names_append,Finset.union_assoc,ih]
      simp [names]
    | reverse e f =>
      simpa only [inside,SiteEnd.names,List.toFinset_nil,Finset.empty_union] using ih

theorem cert_origins {a b : P} (s : Sites table a b) :
    s.certs.image PointCertificate.origin=s.selected := by
  have at_ (p : P) : p.names.toFinset.image PointCertificate.origin=selectionsAt p := by
    cases p <;> simp [SiteEnd.names,selectionsAt]
  induction s with
  | done => simp [Sites.certs,Sites.records,Sites.selected,cert_names,at_]
  | @step p q t cell tail ih =>
    have certs : (Sites.step cell tail).certs=p.names.toFinset∪tail.certs := by
      simp only [Sites.certs,Sites.records,List.flatMap_cons,cert_names,List.toFinset_append]
    rw [certs,Finset.image_union,at_,ih,Sites.selected]

variable {a : SiteEnd S T G} {b : EdgeEquality S T G} {x : SiteEnd T S K} {y : EdgeEquality T S K}
    {s : Sites table a (.equality b)} {r : Opposite (K:=K) other s.bands}
    {t : Sites other x (.equality y)} {u : Opposite (K:=G) table t.bands}

theorem Swapped.selections (swap : Swapped s r t u) :
    t.certs=r.selections ∧ u.selections=s.certs := by
  rw [←names_inside t,←names_outside r,←names_outside u,←names_inside s,swap.forward,swap.reverse,names_active]
  simp [SiteEnd.names]

theorem Swapped.reserve (swap : Swapped s r t u) (csp : ℕ) :
    archivePotential T S t.selected (u.selections.image PointCertificate.origin) t.energy u.energy csp ≤
    archivePotential S T s.selected (r.selections.image PointCertificate.origin) s.energy r.energy csp := by
  have left : t.energy ≤ r.energy := by
    rw [←credit_inside,←credit_outside,swap.forward]
    exact credit_active _
  have right : u.energy=s.energy := by rw [←credit_inside,←credit_outside,swap.reverse]
  rw [archivePotential_swap,swap.selections.2,cert_origins,←cert_origins t,swap.selections.1,right]
  unfold archivePotential
  omega

end Exchange

end DCH.Merger
