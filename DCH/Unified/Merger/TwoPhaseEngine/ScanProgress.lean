module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanTrace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)
open GuardWindowBridge Schedule
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}

def packScan (s : State) (a b : Bank) : Triple := (s.extend a).extend b

theorem packScan.get (s : State) (a b : Bank) (i : Fin R_tp) :
    (packScan s a b).reg (primary i) = s.reg i :=
  (Banks.left_reg (s.extend a).reg b s.heap _).trans (Banks.left_reg ..)

def Halt (out : Triple) :=
  out.reg (primary (port 0)) = out.reg (primary (slot (arg 9)))

structure Progress (τ : Params) (W : EdgeWindows S (discretize T H)) (js : List (Job S T H))
    (events : List Event) (out : Triple) (after_ : ℕ) (more : List (Job S T H))
    (done pending : List SiteData) (later : List Event) (cost : ℕ) : Prop where
  decrease : probes more < probes js
  trace : ∀ ext, Resume τ events later W js more cost (done ++ ext) (pending ++ ext)
  work : Worklist out.heap (more.map Job.z)
  cur : out.reg (primary (port 0)) = front ((more.map Job.z).map SiteData.addr)
  done : more = [] → Halt out
  bill : after_ = reserve more pending
  eventsKept : List.IsSuffix events later
  log : Contact.Log out.heap later
  head : out.reg (primary (slot (Emit.source 3))) = headE later

variable {pending : List SiteData} {later : List Event}

theorem ScanOutcome.progress (res : ScanOutcome x sd τ base h s j js done w g n q W loc start
    events bottom extra out after_ cost more pending later) (src : Source x sd τ s j w g n)
    (sight : j.z.inner ≠ [] → Sight j τ g h loc start) (log : Contact.Log base events)
    (prior : ∀ z ∈ done, Clean base z)
    (head : saved s (Emit.source 3) = headE events) :
    Progress τ W (j::js) events out after_ more done pending later cost ∧
      Seed.Contains base out.heap ∧ ∀ z ∈ pending, Clean out.heap z := by
  have finish {fee : ℕ} {more : List (Job S T H)} {v : State} {a b : Bank} {ps : List SiteData}
      (layout : Layout base v more ps bottom) (hd : saved v (Emit.source 3) = headE events)
      (lt : probes more < probes (j::js)) (resume_ : ∀ ext, Resume τ events events W (j::js) more fee (done ++ ext) (ps ++ ext)) :
      Progress τ W (j::js) events (packScan v a b) (reserve more ps) more done ps events fee ∧
      Seed.Contains base (packScan v a b).heap ∧ ∀ z ∈ ps, Clean (packScan v a b).heap z := by
    obtain ⟨⟨_,sp,_⟩,_,clean,work,cur,zero,_⟩ := layout
    refine ⟨⟨lt,resume_,work,(packScan.get ..).trans cur,?_,rfl,List.suffix_refl _,
      log.mono (fun _ _ lk => (swapSplit sp).read lk),(packScan.get ..).trans hd⟩,fun _ _ lk => (swapSplit sp).read lk,clean⟩
    rintro rfl
    unfold Halt
    rw [packScan.get,packScan.get,cur]
    exact zero.symm
  cases res with
  | paused stop park layout cert =>
    refine finish layout ?_ ?_ (fun _ => resume_pause park cert)
    · rw [park.1,Function.update_of_ne (by decide : Emit.source 3 ≠ arg 3),
        Phase.ready_fixed _ _ _ (by decide),head]
    simp only [probes,List.map_cons,List.sum_cons,Job.budget,probeBudget];omega
  | selected free fits layout _ fixed _ _ drop =>
    refine finish layout ((fixed _ (by decide)).trans head) ?_ (fun _ => resume_selected free fits (Sight.start_column sight src free))
    simp only [probes,List.map_cons,List.sum_cons,Job.budget,westJob,eastJob,SiteEnd.point] at drop ⊢
    omega
  | @inverted t lft rgt i l r ex u p d mid v a b y z z' aux last e f free fork hit
      hp same west east cut first second wr wl pl pr keep log' hd inc fixed cur batch work drop =>
    have sub : Seed.Contains base last.heap := fun _ _ lk => batch.frame _ _ (keep _ _ lk)
    refine ⟨⟨?_,(fun _ => resume_inverted free hit first.column second.column
      (Sight.start_column sight src free)),work.1,
      (packScan.get last lft.reg rgt.reg _).trans cur,by simp,?_,⟨[b,a],rfl⟩,batch.log,
      (packScan.get last lft.reg rgt.reg _).trans batch.head⟩,sub,fun _ m => (prior _ m).mono sub⟩
    · simp only [probes,List.map_cons,List.sum_cons,Job.budget,cutWest,cutEast,
        SiteEnd.point] at drop ⊢
      omega
    simp only [reserve,archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    change _ = siteReserve p.site + (siteReserve d.site + _) + _
    omega

end DCH.Unified.Merger.TwoPhaseEngine.Refine
