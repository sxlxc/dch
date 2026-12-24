module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CommitProgram
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Repair

def Stitched (p : Plan) (rs : List SearchResult) (log : Journal)
    (book : Indexing.Old.Journal) (t : Store DisjointCoreBack.StageWidth 10) : Prop :=
  ∀ regs : Fin R_core → Word, regs ∘ patchSlot = log → regs ∘ sweepSlot = Margin.payload book → ∃ regs' : Fin R_core → Word,
    regs' ∘ slot = regs ∘ slot ∧ regs' ∘ serviceSlot = regs ∘ serviceSlot ∧ join.Runs (p.input regs)
      (Banks.store regs' (Banks.store t.reg (hullArgs p.hull p.jobs) t.heap).reg t.heap)
      (p.clock rs+2000+1+(CutUndo.scrubCost+1+(Margin.price+1+(173*p.count+51)))) p.size

def lane (p : Plan) (u : Store (BridgeWidth+CutWidth) 10) :=
  (Banks.store (Banks.store u.reg (siteArgs p.west p.east) u.heap).reg
    (hullArgs p.hull p.jobs) u.heap).reg


def Rebuild (p : Plan) (rs : List SearchResult) (log : Journal)
    (u : Store (BridgeWidth+CutWidth) 10) : Prop :=
  ∃ x y, u = Banks.store x y u.heap ∧
    patched.Runs (Put.inner (repairArgs p.start p.jobs).reg (words log)
      (renewArgs p.left p.right) p.start.heap) (Put.inner x (words log) y u.heap)
      (p.clock rs + 2000) p.size

theorem restore_cut {p : Plan} {rs : List SearchResult} {log : Journal}
    {t : Store (BridgeWidth+32) 10} {z : Store CutWidth 10}
    (run : Cost.repairPatched.Runs ((repairArgs p.start p.jobs).extend (words log)) t
      (queueWork p.events.length rs + 69 * p.events.length + 2 + 2000)
      (p.start.size+2*p.events.length))
    (same : t.extra = words log)
    (next : renewShortcutsCoreRoutine.Runs ⟨renewArgs p.left p.right,t.heap⟩ z
      (p.left.cost+1+p.right.cost) (t.size+p.left.space+p.right.space)) :
    ∃ u, Rebuild p rs log u ∧ u.heap = z.heap := by
  have joined := Banks.runs (Fin.castAdd _ (Fin.castAdd _ 8)) run next
  let s := t.base (R:=BridgeWidth) (K:=32)
  let b := Banks.store s.reg z.reg z.heap
  have eq : t = s.extend (words log) := by rw [←same];exact (Store.extend_base _).symm
  refine ⟨b,⟨s.reg,z.reg,rfl,?_⟩,rfl⟩
  rw [eq] at joined
  have bound : t.size ≤ p.start.size+2*p.events.length := run.output_size
  have small : (s.extend (words log)).size = t.size := rfl
  exact joined.mono (by unfold Plan.clock;omega) (by unfold Plan.size;omega)

theorem start_runs {p : Plan} {rs : List SearchResult} {u : Store (BridgeWidth+CutWidth) 10}
    (regs : Fin R_core → Word) (go : Rebuild p rs (regs ∘ patchSlot) u) :
    first.Runs (p.input regs) (Banks.store regs (lane p u) u.heap) (p.clock rs + 2000) p.size := by
  obtain ⟨x,y,eq,run⟩ := go
  have ans := Put.run captureSlot regs (siteArgs p.west p.east) (hullArgs p.hull p.jobs) run
  rw [eq]
  exact ans

theorem Rebuild.output_size {p : Plan} {rs : List SearchResult} {log : Journal}
    {u : Store (BridgeWidth+CutWidth) 10} (go : Rebuild p rs log u) : u.size ≤ p.size := by
  obtain ⟨_,_,_,run⟩ := go
  exact run.output_size

def updated (v : CutUndo.Scratch) (log : Journal) : Journal :=
  (v.extend (words log)).reg

theorem erase_runs {regs : Fin R_core → Word} {g : Heap} {v : CutUndo.Scratch}
    (c : Fin Total → Word)
    (clear : CutUndo.scrub.Runs ⟨cuts (regs ∘ patchSlot),g⟩ v CutUndo.scrubCost g.keys.card) :
    erase.Runs (Banks.store regs c g)
      (Banks.store (RegisterMap.words patchSlot regs (updated v (regs ∘ patchSlot))) c v.heap)
      CutUndo.scrubCost g.keys.card := by
  let log := regs ∘ patchSlot
  let s : Store (80+32) 10 := ⟨log,g⟩
  have start : ((⟨cuts log,g⟩ : CutUndo.Scratch).extend (words log)) = s :=
    Store.extend_base s
  have bank := CutUndo.scrub.bank_runs (words log) clear
  rw [start] at bank
  have run := RegisterMap.runs _ patchSlot regs bank
  have e : RegisterMap.store patchSlot regs s = ⟨regs,g⟩ :=
    RegisterMap.store_gather patchSlot ⟨regs,g⟩
  rw [e] at run
  exact (RegisterMap.program (CutUndo.scrub.bank 32) patchSlot).bank_runs c run

theorem finish_runs (p : Plan) (u : Store (BridgeWidth+CutWidth) 10)
    {z : Store 64 10} {v : CutUndo.Scratch} (r : Fin R_core → Word)
    (finish : spliceSitesCoreRoutine.Runs ⟨siteArgs p.west p.east,v.heap⟩ z
      (173*p.count+51) v.size) :
    last.Runs (Banks.store r (lane p u) v.heap)
      (Banks.store r (Banks.store (Banks.store u.reg z.reg z.heap).reg
        (hullArgs p.hull p.jobs) z.heap).reg z.heap) (173*p.count+51) v.size :=
  Banks.right_runs (a:=r)
    ((RegisterMap.program spliceSitesCoreRoutine (Banks.right (BridgeWidth+CutWidth) 64)).bank_runs
      (hullArgs p.hull p.jobs) (Banks.right_runs (a:=u.reg) finish))

theorem sweep_runs {regs : Fin R_core → Word} {g : Heap} {v : CutUndo.Scratch}
    {book : Indexing.Old.Journal} (c : Fin Total → Word)
    (eq : regs ∘ sweepSlot = Margin.payload book)
    (clear : Margin.purge.Runs ⟨Margin.payload book,g⟩ v Margin.price g.keys.card) :
    sweep.Runs (Banks.store regs c g)
      (Banks.store (RegisterMap.words sweepSlot regs v.reg) c v.heap)
      Margin.price g.keys.card := by
  rw [←eq] at clear
  have run := RegisterMap.runs _ sweepSlot regs clear
  have e : RegisterMap.store sweepSlot regs (⟨regs ∘ sweepSlot,g⟩ : CutUndo.Scratch) = ⟨regs,g⟩ :=
    RegisterMap.store_gather sweepSlot ⟨regs,g⟩
  rw [e] at run
  exact (RegisterMap.program Margin.purge sweepSlot).bank_runs c run

theorem stitch {p : Plan} {rs : List SearchResult}
    {u : Store (BridgeWidth+CutWidth) 10} {z : Store 64 10}
    {log : Journal} {v y : CutUndo.Scratch} {book : Indexing.Old.Journal}
    (go : Rebuild p rs log u)
    (clear : CutUndo.scrub.Runs ⟨cuts log,u.heap⟩ v CutUndo.scrubCost u.size)
    (wash : Margin.purge.Runs ⟨Margin.payload book,v.heap⟩ y Margin.price v.size)
    (finish : spliceSitesCoreRoutine.Runs ⟨siteArgs p.west p.east,y.heap⟩ z
      (173*p.count+51) y.size) :
    Stitched p rs log book (Banks.store u.reg z.reg z.heap) := by
  intro regs eq mark
  subst log
  let r := RegisterMap.words patchSlot regs (updated v (regs ∘ patchSlot))
  let out := RegisterMap.words sweepSlot r y.reg
  refine ⟨out,?_,?_,?_⟩
  · funext i
    exact (RegisterMap.outside sweepSlot r y.reg (sweep_memo i)).trans
      (RegisterMap.outside patchSlot regs (updated v (regs ∘ patchSlot)) (patches i))
  · funext i
    refine (RegisterMap.outside sweepSlot r y.reg (sweep_service i)).trans ?_
    apply RegisterMap.outside
    intro j e
    have k := congrArg Fin.val e
    change 16+j.val = (serviceSlot i).val at k
    have := beyond i
    omega
  have same : r ∘ sweepSlot = regs ∘ sweepSlot :=
    funext fun i => RegisterMap.outside patchSlot regs (updated v (regs ∘ patchSlot)) (sweep_patch i)
  have start := start_runs (p:=p) (rs:=rs) regs go
  have mid := erase_runs (regs:=regs) (lane p u) clear
  have phase := sweep_runs (regs:=r) (lane p u) (same.trans mark) wash
  have done := finish_runs p u (v:=y) out finish
  have bound := clear.output_size.trans go.output_size
  exact (Routine.seq_runs zero start (Routine.seq_runs zero mid
    (Routine.seq_runs zero phase done))).mono le_rfl (max_le le_rfl
      (max_le go.output_size (max_le bound (wash.output_size.trans bound))))

def PreparedCommit (log : Journal) (book : Indexing.Old.Journal) (flip : Bool) (pre : ℕ)
    (regs : Fin R_core → Word) (g h : Heap) : Prop :=
  regs ∘ patchSlot = log ∧ regs ∘ sweepSlot = Margin.payload book ∧ Transition flip pre regs g h

end Repair

end DCH.Unified.Merger.PhysMergerFinal.Finish
