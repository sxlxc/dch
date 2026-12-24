module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Project
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Inventory
import Mathlib.Tactic

/-! Construct each physical turn from the resident jobs and the scan cursor. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical
open Decode

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)

open GuardWindowBridge Schedule
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Contact.Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}


variable {pending : List SiteData} {later : List Event} {input : Triple}

open FingerTree24Mut (Item)
variable {m : ℕ} {d : Span} {xs : List Item} {vs : List Loc} {o : Heap} {z : Aux}

theorem nextTurn (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc)
    (init : ScanFrame base input (j::js) [] events) (room : Space m (j::js) [])
    (cap : peak base m + 10 * probes (j::js) + 10 ≤ limit) (inc : Seed.Contains h base)
    (prep : PreparedJobs x sd τ (j::js)) (active : PresentJobs x sd τ h (primaryState input) (j::js))
    (search : Bool → Update.Query)
    (head : input.reg (primary (slot (Emit.source 3))) = headE events)
    (W : EdgeWindows S (discretize T H))
    (idx : Index x (!sd) h τ vs xs o) (dataIn : Seed.Contains o base)
    (cover : Matches τ vs d j) (lead : Leads z xs d) :
    ∃ out k cost more pending later frame new batch o move work,
      Advance x sd τ h base W (j::js) (link input) events out cost more pending later frame new batch o ∧
      PreparedJobs x sd τ more ∧ Space m more (pending ++ []) ∧ probes more < probes (j::js) ∧
      ¬Halt input ∧ round.Runs (input.extend z) (out.extend (record z xs move)) work (limit-1) ∧
      Support τ vs d move js more ∧ work + potential (move.children d) ≤ k + cost + d.pay + turnFee ∧
      ∀ done, TreeBill (Refine.reserve (j::js) done) (Refine.reserve more (pending ++ done)) k opFee := by
  obtain ⟨⟨s,a,b,bottom,rfl,layout⟩,_,log⟩ := init
  rw [primaryState_pack] at active
  rw [packScan.get] at head
  obtain ⟨ready,_,model⟩ := prep _ List.mem_cons_self
  obtain ⟨res,u,mu,_,_,cursor,_,le,_⟩ := active _ List.mem_cons_self
  have vertex : u.eval τ ∈ ClippedChain T ∅ := by
    rw [Contact.raw_chain,←mem_upperChain,←data.contact.other.chain.order]
    exact List.mem_map_of_mem mu
  obtain ⟨⟨query⟩,w,g,n,sub,eq,src⟩ := res.source_frame ready layout inc data.contact.lane
  have sight : j.z.inner ≠ [] → Sight j τ g h loc (u.eval τ) := by
    intro _
    refine data.contact.sight (eq.trans ?_) sub ready.lane.subset vertex le
    rw [access.inverse _ mu];exact cursor
  obtain ⟨out,k,cost,after_,more,pending,later,move,work,run,trace,rnd,support,price⟩ :=
    round_runs src layout query W model sight data access ready events log head data.lanes inc data.cuts search
      (by rw [ready.keys,Candidate.keys,List.length_map]) a b idx dataIn cover lead
  obtain ⟨_,ans⟩ := rnd.legacy (u.eval τ)
  have prog := (ans.progress src sight log (by simp) head).1
  obtain ⟨frame,new,batch,o,step⟩ :=
    advance rnd src layout log sight (ans.presentOf src layout data.contact data.cuts inc active prep) ready.keys prog.head
  rw [prog.bill] at trace
  have bill : TreeBill (Refine.reserve (j::js) []) (Refine.reserve more pending) k opFee := by
    simpa using trace.sum
  refine ⟨_,k,_,_,_,_,_,_,_,_,move,work,by rw [link_pack];exact step,
    ans.preparedOf data.contact data.cuts prep,ans.space src room,prog.decrease,?_,?_,support,price,?_⟩
  · unfold Halt
    rw [packScan.get,packScan.get,src.head]
    have nil : s.reg (slot (arg 9)) = .nil := src.zero
    rw [nil];simp
  · exact run.mono le_rfl ((Nat.add_le_add_right (room.cap layout) 9).trans (by omega))
  intro done
  simpa [Refine.reserve,archiveReserve,Nat.add_assoc] using bill.frame (archiveReserve done)

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
