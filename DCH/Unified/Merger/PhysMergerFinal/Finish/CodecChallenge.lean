module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBegin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCore
import Mathlib.Tactic

/-! Reduce the deeply covered edit obligation to the two possible bridge repairs and the visible output on the new physical lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open TieBookWrapper (volume)
open SpineBack (Output)
variable {P : Invariant} {n A B : ℕ}

theorem inside_at (funds : FundedAt P D root I K u k h x)
    (ends : TaggedCuts x) (mask : Compressed x h g) (deep : Deep x (u p))
    (edit : PerturbedEdit I K b p pkt J G flip) :
    ∃ a lo hi, Inside root I J K G u b flip p pkt h g x a lo hi := by
  let old : ArchivePath.State := ⟨fun i => if i = 2 then .ptr (u p) else .ptr root,h⟩
  have sp : Split old.heap h ∅ :=
    ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  obtain ⟨t,owned,ext,a,lo,hi,rows,l,r,_,post⟩ :=
    slabBody_runs_at (funds.graph.view p) edit sp rfl rfl
  obtain ⟨pre,tail,lane⟩ := post.near.span
  exact ⟨a,lo,hi,edit,(of_layout funds.layout ends).buried lane (by rw [post.pivot];exact deep),
    ends,mask,⟨t,owned,ext,rows,l,r,post⟩,.of_rep funds.rep,funds.history.history⟩

abbrev Width (n : ℕ) := 140+R_win+n

theorem room (n : ℕ) : R_core ≤ Width n :=
  DisjointCoreWindow.width.trans (by unfold Width;omega)

def Complete (P : Invariant) (n A : ℕ) (code : Bool → Routine (Width n) 10) : Prop :=
  ∀ {D root I K u k h J G side p xs f g x} {s t : Full} (extra : Fin n → Word),
    FundedAt P D root I K u k h x →
    Started root I J K G u side p xs h g f s t x →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (s.reg (main 1)) false xs →
    ∃ z u' k' h' w, (code side).Runs (t.extend extra) z w
        (A * (volume I + xs.length) + f.keys.card) ∧
      z.reg (Fin.castAdd n (main 9)) = .ptr root ∧
      Stored P D root J G u' k' h' ∧
      Output false D I J G p u' z.heap h' f (z.reg (Fin.castAdd n (main 0))) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      w + k' ≤ k + A * (1 + xs.length + (I.report J).length)

def deepCode (code : Bool → Routine (Width n) 10) (_flip b : Bool) :=
  Routine.seq (Fin.castAdd n (main 19)) (beginLane.bank n) (code b)

theorem deep_runs {code : Bool → Routine (Width n) 10} (done_ : Complete P n A code)
    (time : A+152 ≤ B) (space : C_spine+5 ≤ B) :
    EditRuns P true (room n) B (deepCode code) := by
  intro D root I K u k h J G b p xs flip f g x s funds _ ends packed deep edit sp ptr top dir input
  obtain ⟨a,lo,hi,inside⟩ := inside_at funds ends packed (deep.mp rfl) edit
  obtain rfl := inside.no_flip
  let v : Full := s.base (R:=140+R_win) (K:=n)
  let extra := s.extra (R:=140+R_win) (K:=n)
  obtain ⟨t,run,out⟩ := inside.beginLane_runs (s:=v) sp ptr top input
  have first := beginLane.bank_runs extra run
  rw [show v.extend extra = s from Store.extend_base _] at first
  obtain ⟨z,u',k',h',w,last,root',rep,res,keep,paid⟩ := done_ extra funds out dir input
  have cap : v.size+4*xs.length+1 ≤ B*(volume I+xs.length)+f.keys.card := by
    have lower : 1 ≤ volume I := by unfold volume;omega
    have le := Nat.mul_le_mul_right (volume I+xs.length) space
    change s.heap.keys.card+4*xs.length+1 ≤ _
    rw [sp.size,packed.keys]
    nlinarith [funds.rep.live_space]
  have budget := Nat.mul_le_mul_right (1+xs.length+(I.report J).length) time
  refine ⟨z,u',k',h',_,(Routine.seq_runs (Fin.castAdd n (main 19)) first last).mono le_rfl
    (max_le cap (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : A ≤ B)) _)),
    root',rep,res,keep,?_⟩
  nlinarith

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
