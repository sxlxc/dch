module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Visit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)

open SymbolicApply

variable {f g u o base h : Heap} {i a n : ℕ} {r : Row}
    {ptr stop next : Word} {s t : State} {low mid up : ℝ}
    {x : Data} {sd : Bool} {T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc} {vs : List Loc} {z : Point}

inductive Span (f : Heap) (stop : Word) : Word → List Loc → Prop
  | nil : Span f stop stop []
  | cons {v next vs} : Fields f v next → Word.ptr v.addr ≠ stop →
      Span f stop next vs → Span f stop (.ptr v.addr) (v::vs)

def sweep := repeatWhileNeq (high 1) (high 2) (port 27) visit

def charge (T : Finset Point) (H : Finset Shortcut) (low up : ℝ) (m : ℕ) :=
  m * perPivot + Wing.rate * volume T H low up + 1

theorem sweep_runs (map : MapAt x sd τ T H f loc) (span : Span f stop ptr vs)
    (tr : Track f base o s g n) (start : bankRegs s 1 = ptr) (end_ : bankRegs s 2 = stop)
    (zero : bankRegs s 15 = .nil) (at_ : bankRegs s 12 = .ptr (loc z).cache)
    (tight : Tight T H z low)
    (ord : vs.Pairwise (fun p q => (p.eval τ).1 < (q.eval τ).1))
    (mem : vs ⊆ x.lane sd) (inside : ∀ w ∈ vs, (w.eval τ).1 ∈ Set.Icc low up)
    (dom : ∀ w ∈ vs, InnerSpan (UpperChain T) (w.eval τ).1) :
    ∃ t h, sweep.Runs s t (charge T H low up vs.length) (s.size+vs.length) ∧
      Track f base o t h (n+vs.length) ∧ Retains x (!sd) τ T H f g h ∧
      (∀ w ∈ vs, AtVertex x (!sd) τ T H h w) ∧ bankRegs t 0 = bankRegs s 0 ∧
      bankRegs t 15 = .nil := by
  induction span generalizing s g n z low with
  | nil =>
    have eq : s.reg (high 1) = s.reg (high 2) := start.trans end_.symm
    exact ⟨s,g,(whileNeq_done (g:=port 27) (body:=visit) eq).mono
      (by unfold charge;omega) le_rfl,tr,fun _ _ hit => hit,by simp,rfl,zero⟩
  | @cons v next vs read diff _ ih =>
    have cv : v ∈ x.lane sd := mem List.mem_cons_self
    have cv' := map.cache _ cv
    have hv := inside v List.mem_cons_self
    obtain ⟨u,k,y,one,tu,rt,av,ty,py,head,cur,tail,nil⟩ :=
      visit_runs map read tr start zero at_ tight hv.1 cv (dom _ List.mem_cons_self)
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ord
    obtain ⟨t,h,two,tt,run,done,eq,zero'⟩ := ih tu cur (tail.trans end_) nil py ty sorted
      (fun _ m => mem (.tail _ m))
      (fun w m => ⟨(lt w m).le,(inside w (.tail _ m)).2⟩) (fun w m => dom w (.tail _ m))
    have ne : s.reg (high 1) ≠ s.reg (high 2) := fun e => diff (start.symm.trans (e.trans end_))
    refine ⟨t,h,(whileNeq_step ne one two).mono ?_ ?_,?_,rt.trans run,?_,eq.trans head,zero'⟩
    · have pay := Nat.mul_le_mul_left Wing.rate (Historical.column_split
        (UpperChain (discretize T H)) hv.1 hv.2)
      have pos : 2 ≤ perPivot := by unfold perPivot;omega
      simp only [charge,List.length_cons,Nat.succ_mul,volume,Nat.mul_add] at pay ⊢
      omega
    · have := one.output_size
      simp only [List.length_cons]
      omega
    · rw [List.length_cons,show n + (vs.length + 1) = n + 1 + vs.length by omega]
      exact tt
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact run _ cv' av
    exact done _ m

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
