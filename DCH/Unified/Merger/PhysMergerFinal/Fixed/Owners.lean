module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Transition
import Mathlib.Tactic

/-! The post-edit lane suffices for the shortcut tests. If a shortcut
excludes a point on a raw edge it excludes at least one endpoint, so
only the two stored owners can affect that point. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open DisjointCoreCreate.Anchors
variable {S V T : Finset Point} {H : Finset Shortcut}
  {τ : Params} {high : Bool} {line : Line}
  {c : PointCertificate S V H} {q : PointCertificate S T H}
  {v : SpliceView} {l r p : Point}

variable {a b w : Loc} {data : Data} {sd : Bool}
open CutList

variable {k k' : Cut} {f : Heap} {x : Point}

def owner (data : Data) (sd : Bool) (w : Loc) : Option Cut :=
  (data.cuts sd).find? fun k => decide (w.shortcut = some k.addr)

theorem owner_mem (found : owner data sd w = some k) :
    k ∈ data.cuts sd ∧ w.shortcut = some k.addr := by
  unfold owner at found
  have eq := List.find?_some found
  exact ⟨List.mem_of_find?_eq_some found,of_decide_eq_true eq⟩

theorem owner_addr (pin : PinnedLane data f sd) (mem : w ∈ data.lane sd) :
    (owner data sd w).map Cut.addr = w.shortcut := by
  cases e : owner data sd w with
  | some k => exact (owner_mem e).2.symm
  | none =>
    cases eq : w.shortcut with
    | none => rfl
    | some i =>
      obtain ⟨k,m,rfl⟩ := pin.owner _ mem _ eq
      exact ((List.find?_eq_none.mp e k m) (decide_eq_true eq)).elim

theorem owner_same (pin : PinnedLane data f sd) (mk : k ∈ data.cuts sd)
    (mk' : k' ∈ data.cuts sd) (eq : k.addr = k'.addr) :
    k.left.point = k'.left.point ∧ k.right.point = k'.right.point := by
  obtain ⟨⟨l,r⟩,_,_,_,_,_,rd,a,b,_⟩ := pin.pins _ k mk
  obtain ⟨⟨l',r'⟩,_,_,_,_,_,rd',a',b',_⟩ := pin.pins _ k' mk'
  rw [eq] at rd
  obtain rfl := Option.some.inj (rd.symm.trans rd')
  rw [Word.ptr.inj (a.symm.trans a')] at l
  rw [Word.ptr.inj (b.symm.trans b')] at r
  exact ⟨(DisjointCoreTwoPhase.Scan.cache_eq (x:=k'.left) ⟨_,l',rfl,rfl,rfl⟩
    ⟨_,l,rfl,rfl,rfl⟩).symm,
    (DisjointCoreTwoPhase.Scan.cache_eq (x:=k'.right) ⟨_,r',rfl,rfl,rfl⟩
      ⟨_,r,rfl,rfl,rfl⟩).symm⟩

def clear (query : Exact.Query) (k : Option Cut) : Bool :=
  k.all fun c => Shadow.accepts true (Exact.sign false query c.left c.right)

def Safe (data : Data) (sd : Bool) (line : Line) (east : Bool) (a b : Loc) : Bool :=
  Transition east line a b && clear (trial line a b) (owner data sd a) &&
    clear (trial line a b) (owner data sd b)

def Precise (τ : Params) (line : Line) (data : Data) (sd : Bool) :=
  (∀ w ∈ data.lane sd, CorrectSign τ line w) ∧
    ∀ a ∈ data.lane sd, ∀ b ∈ data.lane sd, ∀ k ∈ data.cuts sd,
      Exact.SideSign false (trial line a b) τ k.left k.right

theorem precise (line : Line) (data : Data) (sd : Bool) :
    ∀ᶠ τ in levels, Precise τ line data sd := by
  apply Eventually.and
  · filter_upwards [accurate line (data.lane sd)] with τ ok using ok.1
  refine (eventually_all_finite (data.lane sd).finite_toSet).mpr fun a _ =>
    (eventually_all_finite (data.lane sd).finite_toSet).mpr fun b _ =>
      (eventually_all_finite (data.cuts sd).finite_toSet).mpr fun k _ => ?_
  exact decidePred_sound polySideOfMeet
    ![k.left.point,k.right.point,line.a.point,line.b.point,a.point,b.point]

theorem clear_iff (pin : PinnedLane data f sd) (mem : w ∈ data.lane sd)
    (valid : ∀ k ∈ data.cuts sd, (k.left.eval τ).1 < (k.right.eval τ).1)
    {query : Exact.Query} (hit : Exact.Intersection query τ x)
    (sg : ∀ k ∈ data.cuts sd, Exact.SideSign false query τ k.left k.right) :
    clear query (owner data sd w) = true ↔
      ∀ k ∈ data.cuts sd, w.shortcut = some k.addr →
        x.2 ≤ edgeHeight (k.left.eval τ) (k.right.eval τ) x.1 := by
  have ptr := owner_addr pin mem
  cases e : owner data sd w with
  | none =>
    rw [e] at ptr
    simp [clear,←ptr]
  | some k =>
    obtain ⟨mk,eq⟩ := owner_mem e
    have lt := valid k mk
    have sign := Exact.sign_iff (w:=false) hit (sg k mk)
    rw [heightSign lt] at sign
    have rule : clear query (some k) = true ↔
        x.2 ≤ edgeHeight (k.left.eval τ) (k.right.eval τ) x.1 := by
      rw [clear,Option.all_some,accepts_sign sign true]
      simp only [↓reduceIte,←not_lt,mul_pos_iff_of_pos_left (sub_pos.mpr lt),sub_pos]
    rw [rule]
    refine ⟨fun le d md h => ?_,fun g => g k mk eq⟩
    have same := owner_same pin mk md (Option.some.inj (eq.symm.trans h))
    simpa only [Loc.eval,same.1,same.2] using le

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
