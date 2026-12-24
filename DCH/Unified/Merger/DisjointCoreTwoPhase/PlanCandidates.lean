module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardReach
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CoalesceFuse
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TicketWindow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

open ArchiveWindow PerturbCmp Historical Overlay
variable {S V T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {x : Data} {side : Bool} {τ : Params} {f : Heap}
    {rel : SiteBand S T H → SiteData → Prop} {bs : List (SiteBand S T H)}
    {xs zs ys : List SiteData} {s u : State} {d : WindowData}
    {w : ArchiveWindow S V T H D} {csp : ℕ}

theorem opposite_count (op : Opposite (K:=D) tab bs) :
    (bs.filter isForward).length + op.blocks.length = bs.length := by
  induction op with
  | done => rfl
  | forward _ _ _ ih | reverse _ _ _ _ _ _ _ _ ih =>
    simp only [Opposite.blocks,List.filter_cons,isForward,ite_true, Bool.false_eq_true, ite_false,List.length_cons] at *
    omega

structure SecondEntry (d : WindowData) (side : Bool) (s : State) (ys : List SiteData) : Prop where
  head : s.reg (port 0) = front (ys.map SiteData.addr)
  initial : saved s (arg 3) = .nil
  zero : saved s (arg 9) = .nil
  rows : Worklist s.heap ys
  brackets : ∀ y ∈ ys, HasBracket s.heap y
  flags : ∀ y ∈ ys, ReverseTree side s.heap y ∧
    saved s (arg 1) = y.flags ∧ saved s (arg 4) = {y with closed := false}.flags
  directory : saved s (cell 33) = d.head
  retired : saved s retiredSlot = .nil
  fences : ∃ b : SearchBracket d, b.Registers s

/-- The loop pops the candidates in reverse column order. In column order
there is one candidate per stored block, and all other sites are retained. -/
theorem plan_candidates {J I G K old pivot L flip extra}
    (input : TwoPhaseInput s d J G old xs I K side pivot L flip extra)
    (seen : Phase.Registers s u) (plan : w.Plan csp)
    (stack : CoalescingStack (fun j b => j.Valid f x side τ b) f rel u.heap (saved u (arg 3))
      plan.raw.reverse zs plan.core.blocks.reverse) :
    ∃ t g ys k, (packAndFuse side).Runs u t k (u.size + capacity ys) ∧
      Hardware.Audited (packAndFuse side) u t k (u.size + capacity ys) ∧
      SecondEntry d side (candidates side t) ys.reverse ∧
      saved (candidates side t) (Emit.source 3) = saved u (Emit.source 3) ∧
      Retained f .nil g (saved t (cell 31)) zs.reverse ∧
      (∀ i, i ∈ t.heap ↔ i ∈ f ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys) ∧
      (∀ z ∈ zs.reverse, Clean t.heap z) ∧
      ((interiorBands plan.raw).filter isForward).Forall₂ rel zs.reverse ∧
      plan.core.blocks.Forall₂ (CandidateModels side τ) ys ∧
      zs.length + ys.length = (interiorBands plan.raw).length ∧
      k + archiveReserve ys ≤ 386*plan.raw.length + buildCost ys + 13 := by
  obtain ⟨t,g,ys,k,go,audit,ret,out,domain,clean,ordinary,_,models,head,nil,bank,pay⟩ :=
    packAndFuse_coalescing stack (seen.zero input.zero)
      ((seen.fixed _ (by decide) (by decide)).trans input.retained_nil)
  rw [List.reverse_reverse] at ordinary
  rw [List.length_reverse] at pay
  have rows := out.phaseTwo head nil
  have aligned := List.forall₂_reverse_iff.mp models
  have keep (i) (hi : Protected i) (p : i ≠ cell 25) (q : i ≠ cell 31) :=
    (preserved_candidates side t i hi).trans (bank i hi p q)
  have fixed (i) (hi : Protected i) (p : i ≠ cell 25) (q : i ≠ cell 31) (e : i ≠ Emit.source 3) :=
    (keep i hi p q).trans (seen.fixed i hi.1 e)
  obtain ⟨b,reg,_⟩ := input.search
  refine ⟨t,g,ys,k,go,audit,⟨rows.1,rows.2.1,rows.2.2.1,rows.2.2.2.1,
    fun y m => out.brackets y (List.mem_reverse.mp m),rows.2.2.2.2,
    (fixed _ (by unfold Protected;decide) (by decide) (by decide) (by decide)).trans input.directory,
    (fixed _ (by unfold Protected;decide) (by decide) (by decide) (by decide)).trans input.retired_nil,
    ⟨b,?_⟩⟩,keep _ (by unfold Protected;decide) (by decide) (by decide),ret,domain,
    clean,ordinary,aligned,?_,pay⟩
  · constructor <;> rw [fixed _ (by unfold Protected;decide) (by decide) (by decide) (by decide)]
    · exact reg.ul
    · exact reg.uh
    · exact reg.vl
    · exact reg.vh
    · exact reg.left
    exact reg.right
  have count := opposite_count plan.core
  rw [ordinary.length_eq,aligned.length_eq,List.length_reverse] at count
  exact count

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
