module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactRuns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open DisjointCoreWindow DisjointCoreCreate.Bridge Refine Filter Set
variable {x : Data} {sd : Bool} {T : Finset Point} {H : Finset Shortcut}
  {a b v w : Loc} {k : Cut}

/-- The clipped walk jumps from one visible vertex to another. A raw
bracket only excludes its own shortcut from the two endpoints. -/
structure ClearBracket (lane : List Loc) (k : Cut) (a b : Loc) : Prop
    extends SpineFront.Bracket lane k a b where
  clearLeft : a.shortcut = none
  clearRight : b.shortcut = none

def ClearGuards (x : Data) (sd : Bool) (f : Heap) (τ : Params) :=
  ∀ k ∈ x.cuts sd, ∃ a b, ClearBracket (x.lane sd) k a b ∧
    (∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔
      (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1) ∧
    ∃ row, f.lookup k.addr = some row ∧ row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache

theorem Guards.clear (g : Guards x sd f τ)
    (ends : ∀ k ∈ x.cuts sd, ∀ l r, SpineFront.Bracket (x.lane sd) k l r →
      l.shortcut = none ∧ r.shortcut = none) : ClearGuards x sd f τ := by
  intro k mk
  obtain ⟨l,r,br,scope,out⟩ := g k mk
  obtain ⟨left,right⟩ := ends _ mk _ _ br
  exact ⟨l,r,⟨br,left,right⟩,scope,out⟩

def ClearEdge (x : Data) (sd : Bool) (τ : Params) (a b : Loc) :=
  a ∈ x.lane sd ∧ b ∈ x.lane sd ∧ a.shortcut = none ∧ b.shortcut = none ∧
    (a.eval τ).1 < (b.eval τ).1 ∧ ∀ v ∈ x.lane sd,
      (v.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1 → v.shortcut ≠ none

theorem lane_inj (lane : LaneAccess x sd f τ T) (ma : a ∈ x.lane sd) (mb : b ∈ x.lane sd)
    (eq : (a.eval τ).1 = (b.eval τ).1) : a = b := by
  have nd : ((x.lane sd).map (Loc.eval τ)).Nodup := by
    rw [lane.chain.order]
    exact (upperChain_increasing _).imp fun lt e => lt.ne (congrArg Prod.fst e)
  have mem (v) (m : v ∈ x.lane sd) : v.eval τ ∈ upperVertices T := by
    rw [←mem_upperChain,←lane.chain.order];exact List.mem_map_of_mem m
  exact List.inj_on_of_nodup_map nd ma mb (upperVertex_x_injective (mem _ ma) (mem _ mb) eq)

theorem ClearEdge.cut (pair : ClearEdge x sd τ a b) (lane : LaneAccess x sd f τ T)
    (runs : ClearGuards x sd f τ) (mv : v ∈ x.lane sd)
    (col : (v.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1) :
    ∃ k ∈ x.cuts sd, (∀ w ∈ x.lane sd, (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1 →
      w.shortcut = some k.addr) ∧
      ∃ row, f.lookup k.addr = some row ∧ row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache := by
  obtain ⟨ma,mb,ca,cb,_,none⟩ := pair
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (none _ mv col)
  obtain ⟨k,mk,rfl⟩ := lane.pin.owner v mv i hi
  obtain ⟨l,r,br,scope,out⟩ := runs k mk
  obtain ⟨vl,vr⟩ := (scope _ mv).mp hi
  obtain ⟨al,rb⟩ := col
  have left : l = a := by
    apply lane_inj lane br.left ma
    exact le_antisymm (le_of_not_gt fun bad =>
        none l br.left ⟨bad,vl.trans rb⟩ br.clearLeft)
      (le_of_not_gt fun bad => by
        have eq := (scope _ ma).mpr ⟨bad,al.trans vr⟩
        rw [ca] at eq;contradiction)
  have right : r = b := by
    apply lane_inj lane br.right mb
    exact le_antisymm (le_of_not_gt fun bad => by
        have eq := (scope _ mb).mpr ⟨vl.trans rb,bad⟩
        rw [cb] at eq;contradiction)
      (le_of_not_gt fun bad => none r br.right ⟨al.trans vr,bad⟩ br.clearRight)
  subst l r
  exact ⟨k,mk,fun _ m => (scope _ m).mpr,out⟩

theorem ClearEdge.both (pair : ClearEdge x sd τ a b)
    (lane : LaneAccess x sd f τ T) (runs : ClearGuards x sd f τ) :
    Wing.Hop f true a b ∧ Wing.Hop f false b a := by
  obtain ⟨ma,mb,ca,cb,lt,_⟩ := id pair
  obtain ⟨mid,pre,tail,eq,_⟩ := lane.pin.between lane.chain ma mb lt
  have inside (w) (m : w ∈ mid) : w ∈ x.lane sd ∧
      (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1 := by
    have ord := upperChain_increasing T
    rw [←lane.chain.order,List.pairwise_map,eq] at ord
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
    exact ⟨by simp [eq,m],low w (List.mem_append_left _ m),
      (List.pairwise_append.mp rest).2.2 w m _ List.mem_cons_self⟩
  cases mid with
  | nil =>
    obtain ⟨l,r⟩ := direct_pair lane (a:=a) (b:=b) ⟨_,_,eq⟩
    exact ⟨arrive lane l mb ca (.inl ⟨_,_,eq⟩) (.inl ⟨cb,rfl⟩),arrive lane r ma cb (.inr ⟨_,_,eq⟩) (.inl ⟨ca,rfl⟩)⟩
  | cons u mid =>
    have mu := inside u List.mem_cons_self
    obtain ⟨k,mk,own,_,rd,l,r⟩ := pair.cut lane runs mu.1 mu.2
    have fw := (direct_pair lane (a:=a) (b:=u) ⟨_,_,eq⟩).1
    obtain ⟨xs,z,last⟩ : ∃ xs z, u::mid = xs ++ [z] :=
      ⟨_,_,(List.dropLast_append_getLast (List.cons_ne_nil u mid)).symm⟩
    have mz := inside z (by rw [last];simp)
    have bw := (direct_pair lane (a:=z) (b:=b) ⟨pre++a::xs,tail,by rw [last] at eq;simp [eq]⟩).2
    exact ⟨arrive lane fw mu.1 ca (.inl ⟨_,_,eq⟩) (.inr ⟨k,mk,own _ mu.1 mu.2,_,rd,r⟩),
      arrive lane bw mz.1 cb (.inr ⟨pre++a::xs,tail,by rw [last] at eq;simp [eq]⟩) (.inr ⟨k,mk,own _ mz.1 mz.2,_,rd,l⟩)⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
