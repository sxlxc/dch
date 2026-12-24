module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Shoot
import Mathlib.Tactic

/-! The representative chain stores each unmarked vertex and each boundary vertex of a covered run. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

open FingerTree24Mut
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {back : Bool} {cert : PointCertificate S T H} {j₀ : ColumnRay.Shot}
  {P Q : Point} {s t : State} {r r' : Fin 32}

open DisjointCoreCreate.Bridge (Consecutive)
variable {u v w m n : Loc} {R : State → Prop}

def reps (x : Data) (sd : Bool) (τ : Params) : Finset Point :=
  (((x.lane sd).filter fun v => decide (Exposed (x.lane sd) v)).map (Loc.eval τ)).toFinset

theorem mem_reps : P ∈ reps x sd τ ↔ ∃ v ∈ x.lane sd, Exposed (x.lane sd) v ∧ v.eval τ = P := by
  simp [reps,and_assoc]

theorem Surface.chain (srf : Surface x sd f τ T H) :
    ClippedChain (reps x sd τ) ∅ = (reps x sd τ : Set Point) := by
  have sub : (reps x sd τ : Set Point) ⊆ upperVertices T := by
    intro z n
    obtain ⟨v,m,_,rfl⟩ := mem_reps.mp n
    exact srf.vertex m
  rw [show ClippedChain (reps x sd τ) ∅ = upperVertices (reps x sd τ) by
    simp [ClippedChain,upperVertices,clippedRegion]]
  apply Set.Subset.antisymm (upperVertices_subset _)
  have le := upperClosure_mono (fun z n => upperVertices_subset _ (sub n))
  exact fun _ m => ⟨subset_upperClosure _ m,fun _ a _ b => (sub m).2 (le a) (le b)⟩

theorem Surface.in_reps (srf : Surface x sd f τ T H) (m : a ∈ x.lane sd) :
    a.eval τ ∈ ClippedChain (reps x sd τ) ∅ ↔ Exposed (x.lane sd) a := by
  rw [srf.chain]
  refine ⟨fun n => ?_,fun exposed => mem_reps.mpr ⟨a,m,exposed,rfl⟩⟩
  obtain ⟨v,mv,ok,e⟩ := mem_reps.mp n
  exact Contact.lane_inj srf.lane mv m (congrArg Prod.fst e) ▸ ok

theorem Run.exposed (run : Run x sd back τ f k a u v b) :
    Exposed (x.lane sd) u ∧ Exposed (x.lane sd) v := by
  constructor
  · exact .inr ⟨a,by cases back <;> [exact .inr run.first;exact .inl run.first],
      by rw [run.firstMark];exact run.left⟩
  exact .inr ⟨b,by cases back <;> [exact .inl run.last;exact .inr run.last],
    by rw [run.lastMark];exact run.right⟩

theorem Run.range (srf : Surface x sd f τ T H) (run : Run x sd back τ f k a u v b)
    (m : w ∈ x.lane sd) (own : w.shortcut = some k.addr) :
    col τ back u ≤ col τ back w ∧ col τ back w ≤ col τ back v := by
  have left := run.first
  have right := run.last
  obtain ⟨l,r⟩ := (run.scope w m).mp own
  cases back <;> simp only [Pair,col,axis,↓reduceIte,Bool.false_eq_true,neg_lt_neg_iff,
    neg_le_neg_iff] at l r left right ⊢
  · exact ⟨(left.eval srf.lane.chain.order).2.2.2 _ (srf.vertex m) l,
      le_of_not_gt fun bad => r.not_ge ((right.eval srf.lane.chain.order).2.2.2 _ (srf.vertex m) bad)⟩
  exact ⟨le_of_not_gt fun bad => l.not_ge ((left.eval srf.lane.chain.order).2.2.2 _ (srf.vertex m) bad),
    (right.eval srf.lane.chain.order).2.2.2 _ (srf.vertex m) r⟩

theorem Run.outside (srf : Surface x sd f τ T H) (run : Run x sd back τ f k a u v b)
    (m : w ∈ x.lane sd) (own : w.shortcut = some k.addr) (op : Exposed (x.lane sd) w) :
    w = u ∨ w = v := by
  obtain ⟨l,r⟩ := (run.scope _ m).mp own
  rcases op with cl|⟨z,pair,ne⟩
  · rw [cl] at own;contradiction
  have bad : col τ back z ∉ Ioo (col τ back a) (col τ back b) := by
    have mz : z ∈ x.lane sd := pair.elim (fun p => p.mem.2) (fun p => p.mem.1)
    exact mt (run.scope _ mz).mpr (by rw [←own];exact ne)
  have ord := run.range srf m own
  have front := run.first
  have rear := run.last
  cases back <;> simp only [Pair,col,axis,↓reduceIte,Bool.false_eq_true,neg_lt_neg_iff,
    neg_le_neg_iff,mem_Ioo] at l r front rear ord bad
  · rcases pair with p|p
    · have e := p.eval srf.lane.chain.order
      exact .inr (Contact.lane_inj srf.lane m rear.mem.1 (le_antisymm ord.2 (le_of_not_gt
        fun lt => bad ⟨l.trans e.2.2.1,(e.2.2.2 _ (srf.vertex rear.mem.1) lt).trans_lt
          (rear.eval srf.lane.chain.order).2.2.1⟩)))
    have e := p.eval srf.lane.chain.order
    exact .inl (Contact.lane_inj srf.lane m front.mem.2 (le_antisymm (le_of_not_gt fun lt =>
      bad ⟨lt_of_not_ge fun le => lt.not_ge (e.2.2.2 _ (srf.vertex front.mem.2)
        (le.trans_lt (front.eval srf.lane.chain.order).2.2.1)),e.2.2.1.trans r⟩) ord.1))
  rcases pair with p|p
  · have e := p.eval srf.lane.chain.order
    exact .inl (Contact.lane_inj srf.lane m front.mem.1 (le_antisymm ord.1 (le_of_not_gt
      fun lt => bad ⟨(e.2.2.2 _ (srf.vertex front.mem.1) lt).trans_lt
        (front.eval srf.lane.chain.order).2.2.1,r.trans e.2.2.1⟩)))
  have e := p.eval srf.lane.chain.order
  exact .inr (Contact.lane_inj srf.lane m rear.mem.2 (le_antisymm (le_of_not_gt fun lt =>
    bad ⟨e.2.2.1.trans l,lt_of_not_ge fun le => lt.not_ge (e.2.2.2 _ (srf.vertex rear.mem.2)
      (le.trans_lt (rear.eval srf.lane.chain.order).2.2.1))⟩) ord.2))

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
