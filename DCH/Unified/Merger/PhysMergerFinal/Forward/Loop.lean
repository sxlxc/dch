module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Restart
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Next
import Mathlib.Tactic

/-! The physical loop leaves a decodable postfix forest on its third stack. -/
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

variable {m : ℕ}

open FingerTree24Mut (Item)
variable {d : Span} {xs : List Item} {vs : List Loc} {o : Heap} {z : Aux}
  {parent : Heap} {ds : List Span}

private theorem joinMatches {rs ts : List Span} {ps qs : List (Job S T H)}
    (l : List.Forall₂ (Forward.Matches τ vs) rs ps)
    (r : List.Forall₂ (Forward.Matches τ vs) ts qs) :
    List.Forall₂ (Forward.Matches τ vs) (rs ++ ts) (ps ++ qs) := by
  induction l with
  | nil => exact r
  | cons h _ ih => exact .cons h ih

def rate := turnFee + 18

theorem loop (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc)
    (init : ScanFrame base input js [] events) (room : Space m js [])
    (cap : peak base m + 10 * probes js + 10 ≤ limit) (inc : Seed.Contains h parent)
    (prep : PreparedJobs x sd τ js) (active : PresentJobs x sd τ h (primaryState input) js)
    (search : Bool → Update.Query)
    (head : input.reg (primary (slot (Emit.source 3))) = headE events)
    (idx : Index x (!sd) h τ vs xs o) (dataIn : Seed.Contains o parent)
    (log : Contact.Log parent events)
    (st : Managed parent base xs z ds) (match_ : List.Forall₂ (Forward.Matches τ vs) ds js)
    (done : List SiteData) :
    ∃ out z' ys freshE results ops work os batch total,
      program.Runs (input.extend z) (out.extend z') work limit ∧ z' 0 = z 0 ∧ Halt out ∧ out.reg (primary (slot (arg 9))) = .nil ∧
      Contact.Log out.heap (freshE ++ events) ∧ out.reg (primary (slot (Emit.source 3))) = headE (freshE ++ events) ∧
      Forest τ W js os results ∧ Emissions τ events (freshE ++ events) results ∧
      FrontRows τ done (ys ++ done) results ∧
      TreeBill.Trace (Refine.reserve js done) (archiveReserve (ys ++ done)) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = js.length + 2*decisions results ∧
      ops.length ≤ probes js ∧ Priced ops.length results total ∧
      work ≤ (ops.map Prod.fst).sum + total + rate*ops.length + potential ds + 1 ∧
      Inventory x sd h parent (link input) out freshE batch os ys ∧ os.length = ops.length ∧ Carries x sd js ys := by
  generalize eq : probes js = n
  induction n using Nat.strong_induction_on generalizing js input done events base m parent ds z with
  | h n ih =>
  cases js with
  | nil =>
    cases match_
    obtain rfl := st.empty
    have reg := init.region
    have live := init.2.2.mono reg.keep
    obtain ⟨⟨s,a,b,_,rfl,lay⟩,_⟩ := init
    have size : (packScan s a b).size ≤ limit := by
      have le := room.size lay
      change s.size ≤ limit
      unfold peak at cap
      omega
    have zero : (packScan s a b).reg (primary (slot (arg 9))) = .nil :=
      (packScan.get ..).trans lay.2.2.2.2.2.1
    have halt : Halt (packScan s a b) := by
      rw [Halt,zero,packScan.get]
      exact lay.2.2.2.2.1
    have stop : ((packScan s a b).extend z).reg (main (primary (port 0))) =
        ((packScan s a b).extend z).reg Forward.zero := by rw [Forward.zero,main_get',main_get'];exact halt
    refine ⟨_,z,[],[],[],[],1,[],[],0,(whileNeq_done stop).mono le_rfl size,rfl,halt,zero,live,head,
      .nil,.empty,.empty,?_,by simp,rfl,by simp,.empty,by simp [potential],
      ⟨by simpa [footprint] using reg,rfl,by simp,by simp,True.intro,rfl,rfl,by simp,⟨rfl,by simp⟩,by simp⟩,rfl,by simp [Carries,References]⟩
    simpa [Refine.reserve,archiveReserve] using TreeBill.Trace.nil (archiveReserve done)
  | cons j js =>
    cases match_ with
    | @cons d _ ds _ cur rest =>
    obtain ⟨_,reg,_,_,lead⟩ := id st
    obtain ⟨mid,k,fee,more,pending,later,frame,new,ids,op,move,time,step,ready,space,lt,ne,turn,
      ⟨newJobs,eq',match'⟩,price_,bill⟩ :=
      nextTurn data access init room cap (fun _ _ lk => reg.keep _ _ (inc _ _ lk)) prep active search head W
        idx (fun _ _ lk => reg.keep _ _ (dataIn _ _ lk)) cur (show Leads z xs d from lead)
    obtain ⟨room',cap'⟩ := step.capacity space cap lt
    obtain ⟨v,z',g,core,adjust_,proj,st',keep,cap'',init',active',lg,head'⟩ :=
      step.restart (move:=move) st log cap'
    have sub : Seed.Contains h core := fun _ _ rd => proj.grows.keep _ _ (inc _ _ rd)
    have din : Seed.Contains o core := fun _ _ rd => proj.grows.keep _ _ (dataIn _ _ rd)
    have ok : List.Forall₂ (Forward.Matches τ vs) (move.children d ++ ds) more := by
      rw [eq']
      exact joinMatches match' rest
    obtain ⟨out,z'',ys,freshE,rs,ops,work,os,batch,total,go,kept,halt,zero,log',hd,hist,emitted,parked,
      tr,price,num,le,paid,pay,inventory,len,carry⟩ :=
      ih _ (lt.trans_eq eq) init' room' cap'' sub ready active' head' din lg st' ok (pending ++ done) rfl
    obtain ⟨results,valid,cols,rows,count,charge⟩ := step.trace done _ _ _ hist emitted
    have first := body_runs (by omega) turn adjust_
    have run := whileNeq_step (show (input.extend z).reg (main (primary (port 0))) ≠
      (input.extend z).reg Forward.zero from by rw [Forward.zero,main_get',main_get'];exact ne) first go
    have same : freshE ++ new ++ events = freshE ++ later := by rw [List.append_assoc,step.eventsEq]
    refine ⟨out,z'',ys ++ pending,freshE ++ new,results,(k,opFee)::ops,_,os ++ [op],batch ++ ids,fee+total,
      run.mono le_rfl ?_,kept.trans keep,halt,zero,by rwa [same],by rwa [same],valid,by rwa [same],
      by rw [List.append_assoc];exact rows _ parked,
      by rw [List.append_assoc];exact .cons (bill _) tr,?_,?_,?_,charge _ _ paid,?_,proj.merge inventory,by simp [len],?_⟩
    · have := first.output_size
      have := first.input_size
      omega
    · rintro op m
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      exact price op m
    · rw [List.length_cons,num,count,Nat.add_comm]
    · rw [List.length_cons];omega
    · simp only [List.map_cons,List.length_cons,List.sum_cons,potential,List.map_append,List.sum_append,
        rate,Nat.mul_add,Nat.mul_one] at price_ pay ⊢
      omega
    intro names v mv
    obtain ⟨haveNames,refs⟩ := step.names names
    exact (List.mem_append.mp mv).elim (carry haveNames _) (refs _)

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
