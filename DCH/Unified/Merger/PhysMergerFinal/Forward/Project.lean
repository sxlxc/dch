module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Inventory
import Mathlib.Tactic

/-! The physical heap includes a stack of sibling intervals. Only jobs
and emitted rows contribute to the logical inventory. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}

open TieBookWrapper (Row)
variable {ds : List Span} {ids : List ℕ} {frame : Heap} {inv : Bool}

variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {out : Triple} {after_ cost : ℕ}
  {q : PayloadQuery j.state j.a j.d} {pending : List SiteData} {later : List Event} {input : Triple}

variable {stack : List ℕ} {old : Word} {op : Decode.Op} {new : List Event}

theorem Projection.log (step : Projection x sd h base frame old u new ids op pending)
    (prior : Contact.Log base events) (all : Contact.Log g later)
    (eq : later = new ++ events) (st : Region g frame stack) : Contact.Log frame later := by
  subst later
  have past := prior.mono step.grows.keep
  refine ⟨all.unique,?_,?_,all.links⟩
  · intro e me
    rcases List.mem_append.mp me with m|m
    · have mem : e.slot ∈ frame := (step.grows.domain _).mpr (.inl
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨e,m,by simp [eventRows]⟩)))))
      exact (projected st _ mem).trans (all.live e me)
    exact past.live _ m
  intro e me
  rcases List.mem_append.mp me with m|m
  · obtain ⟨_,_,_,eq,lk⟩ := step.dividers e m
    exact ⟨_,eq,Finmap.mem_of_lookup_eq_some lk⟩
  exact past.dividers _ m

theorem scan_transfer (regs : v.reg = u.reg) (rows : Region v.heap frame (footprint js []))
    (eq : ∀ i ∈ footprint js [], v.heap.lookup i = u.heap.lookup i)
    (init : ScanFrame g u js done events)
    (active : PresentJobs x sd τ h (primaryState u) js)
    (lg : Contact.Log frame events) :
    ScanFrame frame v js [] events ∧ PresentJobs x sd τ h (primaryState v) js := by
  obtain ⟨⟨s,a,b,bot,rfl,_,_,_,work,head,nil,top,_⟩,_⟩ := init
  obtain ⟨r,h'⟩ := v
  dsimp only at regs
  subst r
  let s' : State := ⟨s.reg,h'⟩
  refine ⟨⟨⟨s',a,b,bot,rfl,rows.split,rows.unique,by simp,Phase.worklist_move work ?_,head,nil,top,
    True.intro⟩,by simp,lg⟩,?_⟩
  · intro i mi _ lk
    exact (eq _ (by simpa [footprint] using mi)).trans lk
  change PresentJobs x sd τ h (primaryState (packScan s' a b)) js
  rw [primaryState_pack] at active ⊢
  intro job mj
  obtain ⟨res,bracket⟩ := active _ mj
  have same (i) (hi : i ∈ job.z.ids) : s'.heap.lookup i = s.heap.lookup i :=
    eq i (List.mem_flatMap.mpr ⟨_,List.mem_append_left _ (List.mem_map_of_mem mj),hi⟩)
  refine ⟨res.move same ?_,?_⟩
  · exact ⟨rfl,rfl⟩
  simpa only [Straddles,field,same _ (by simp [site_parts] : job.z.addr ∈ job.z.ids)] using bracket

theorem Change.scan (ch : Change g frame u v (footprint js []))
    (init : ScanFrame g u js done events)
    (active : PresentJobs x sd τ h (primaryState u) js)
    (lg : Contact.Log frame events) :
    ScanFrame frame v js [] events ∧ PresentJobs x sd τ h (primaryState v) js :=
  scan_transfer ch.same ch.rows ch.eq init active lg

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
