module

public import DCH.Merger.SourceFaceBlank
public import DCH.Merger.ClipNavigationIndex
import Mathlib.Tactic

/-! Lookup among the cut records reachable at the six slots of an edited triple. The full owner table serves only as the specification. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay ApplyShortcuts Reestablish
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace
variable {l r p q v : Point} {L R D : List Point} {x : ℝ}
local notation "B" => clippedRegion (upperClosure T) H

open CreateShortcuts
variable {old : List CutGuard} {g : CutGuard} {k : Shortcut} {edge : Point → Option CutGuard}

variable {ps : List Point} {gs' : List CutGuard}

def hits (edge : Point → Option CutGuard) (ps : List Point) := ps.filterMap edge

def pick (gs : List CutGuard) (p : Point) := gs.find? (fun g => decide (g.cut.height p.1<p.2))

def Contacts (T : Finset Point) (H : Finset Shortcut) (a b : ℝ) (ps : List Point) :=
  ∀p,p∈ps ↔ p∈ClippedChain T H ∧ p.1∈Icc a b

theorem Contacts.seen (data : Contacts T H a b ps) : ps≠[] ↔ Covered T H a b := by
  constructor
  · intro ne
    cases ps with
    | nil => contradiction
    | cons p rest => exact ⟨p,(data _).mp List.mem_cons_self⟩
  · rintro ⟨p,v,x⟩ eq
    have m := (data _).mpr ⟨v,x⟩
    rw [eq] at m
    cases m

theorem Contacts.covers (data : Contacts T H a b ps) (nonempty : ps≠[])
    (index : Extents T H old) (inc : Incidences old edge)
    (pos : x∈Icc a b) (cross : x∈Icc g.lo g.hi) (m : g∈old) :
    g∈hits edge ps := by
  obtain ⟨q,v,h,r⟩ := touched index (data.seen.mp nonempty) m cross pos
  exact List.mem_filterMap.mpr ⟨q,(data _).mpr ⟨v,h⟩,(inc q g).mpr ⟨m,r⟩⟩

theorem hits_in (inc : Incidences old edge) (m : g∈hits edge ps) : g∈old := by
  obtain ⟨q,_,hit⟩ := List.mem_filterMap.mp m
  exact ((inc q g).mp hit).1

theorem Contacts.owner (data : Contacts T H a b ps) (nonempty : ps≠[])
    (index : Extents T H old) (inc : Incidences old edge)
    (vert : p∈upperVertices T) (pos : p.1∈Icc a b) :
    pick (hits edge ps) p=some g ↔ g∈old ∧ g.cut.height p.1<p.2 := by
  constructor
  · intro h
    have yes := List.find?_some h
    exact ⟨hits_in inc (List.mem_of_find?_eq_some h),of_decide_eq_true yes⟩
  rintro ⟨m,above⟩
  have col := owner_range index m vert above
  have found : (pick (hits edge ps) p).isSome :=
    List.find?_isSome.mpr ⟨_,data.covers nonempty index inc pos col m,decide_eq_true above⟩
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp found
  have seen := hits_in inc (List.mem_of_find?_eq_some hw)
  have test := List.find?_some hw
  have other := owner_range index seen vert (of_decide_eq_true test)
  rcases ordered_alternatives index.order seen m with eq|lt|gt
  · exact eq ▸ hw
  · exact (lt.not_ge (col.1.trans other.2)).elim
  · exact (gt.not_ge (other.1.trans col.2)).elim

theorem Contacts.mark (data : Contacts T H a b ps) (nonempty : ps≠[])
    (index : Extents T H old) (inc : Incidences old edge)
    {z : MarkedVertex} (vert : z.p∈upperVertices T) (pos : z.p.1∈Icc a b)
    (valid : z.Valid H) {get : Shortcut → CutGuard}
    (get_ : ShortcutExtentRepair.Addressed old get) :
    pick (hits edge ps) z.p=z.owner.map get := by
  cases eq : z.owner with
  | none =>
    cases h : pick (hits edge ps) z.p with
    | none => rfl
    | some g =>
      obtain ⟨m,above⟩ := (data.owner nonempty index inc vert pos).mp h
      have on_ := (valid g.cut).mpr ⟨(index.members _).mpr ⟨g,m,rfl⟩,above⟩
      rw [eq] at on_
      contradiction
  | some k =>
    obtain ⟨m,above⟩ := (valid k).mp eq
    obtain ⟨g,mem,rfl⟩ := (index.members _).mp m
    rw [Option.map_some,get_ g mem]
    exact (data.owner nonempty index inc vert pos).mpr ⟨mem,above⟩

end SourceFace

end DCH.Merger
