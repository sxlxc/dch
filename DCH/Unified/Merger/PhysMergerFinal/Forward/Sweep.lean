module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.History
public import DCH.Unified.Merger.PhysMergerFinal.Decode.History
import Mathlib.Tactic

/-! Complete the marked sweep over the original worklist and split off
the event log. The output stack is recorded in the execution history. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Decode
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}

open DCH.Unified.JoinDelete
open Mixed (Ledger)
open Mixed.Sweep (Input)

variable {d : Bool} {limit B : ℕ}

def charge (B n picks : ℕ) := extraRate*((1+B)*n+picks)

theorem charge_cons (B n p m : ℕ) :
    charge B (n+1) (p+m) = extraRate*(1+B+p) + charge B n m := by
  unfold charge
  ring

theorem dispatch_loop (pre : Input x d τ h base s items prior)
    (data : Ribbon.Scanner x (!d) τ h S T H loc) (access : Ribbon.Locator x (!(!d)) τ loc)
    (search : Bool → Update.Query)
    (W : EdgeWindows S (discretize T H)) (a b : Contact.Bank) (old : Aux) (scratch : Scratch)
    (ok : ∀ item ∈ items, Ready x d τ h s.heap B item)
    (cap : s.size + (items.map (Budget B)).sum ≤ limit) :
    ∃ t a' b' w r' frame ys fresh tested picked k,
      (sweep d).Runs (load s a b old scratch) (load t a' b' w r')
        (k+charge B items.length picked) limit ∧
      Input x d τ h frame t ([] : List (Item S T H)) (fresh ++ prior) ∧
      History x d h τ W base s prior items frame t ys fresh tested picked k := by
  induction items generalizing s base prior a b old scratch with
  | nil =>
    have halt : (load s a b old scratch).reg (pin (port 0)) = (load s a b old scratch).reg (pin (slot (arg 9))) := by
      rw [get,get]
      exact pre.head.trans pre.zero.symm
    exact ⟨s,a,b,old,scratch,base,[],[],0,0,1,(whileNeq_done halt).mono (Nat.le_add_right ..)
      ((Nat.le_add_right ..).trans cap),pre,.stop⟩
  | cons item items ih =>
    obtain ⟨v,c,e,u,r₁,frame,ys,fresh,r,p,k,one,next,record,kept⟩ := dispatch pre data access search W a b old scratch (ok _ List.mem_cons_self)
    rw [List.map_cons,List.sum_cons,←Nat.add_assoc] at cap
    have le := (Nat.le_add_right ..).trans cap
    have sz : v.size ≤ s.size + Budget B item := one.output_size
    have ready (job) (mj : job ∈ items) : Ready x d τ h v.heap B job := by
      apply (ok job (.tail _ mj)).move
      exact kept _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem (f:=Item.site) mj,by simp [site_parts]⟩)
    obtain ⟨t,a',b',w,r',last,zs,later,q,m,n,more,done,hist⟩ :=
      ih next c e u r₁ ready ((Nat.add_le_add_right sz _).trans cap)
    have ne : (load s a b old scratch).reg (pin (port 0)) ≠ (load s a b old scratch).reg (pin (slot (arg 9))) := by
      rw [get,get]
      rw [pre.head,←reg_saved,pre.zero];simp [Mixed.Sweep.sites,front,optPtr]
    refine ⟨t,a',b',w,r',last,zs++ys,later++fresh,r+q,p+m,k+2+n,?_,by rw [List.append_assoc];exact done,
      .step record hist kept⟩
    exact (whileNeq_step ne one more).mono (by rw [List.length_cons,charge_cons];omega) (max_le
      (max_le (one.input_size.trans le) le) (max_le (sz.trans le) le_rfl))

theorem sweep_runs (pre : Input x d τ h base s items [])
    (data : Ribbon.Scanner x (!d) τ h S T H loc) (access : Ribbon.Locator x (!(!d)) τ loc)
    (search : Bool → Update.Query)
    (W : EdgeWindows S (discretize T H)) (a b : Contact.Bank) (old : Aux) (scratch : Scratch)
    (ok : ∀ item ∈ items, Ready x d τ h s.heap B item)
    (cap : s.size + (items.map (Budget B)).sum ≤ limit) :
    ∃ t a' b' w r' ys events tested picked k ids rest,
      (sweep d).Runs (load s a b old scratch) (load t a' b' w r')
        (k+charge B items.length picked) limit ∧
      SweepAudit (sweep d) (load s a b old scratch) (load t a' b' w r')
        (k+charge B items.length picked) limit ∧
      t.reg (port 0) = .nil ∧ saved t (arg 9) = .nil ∧ saved t (Emit.source 3) = headE events ∧
      History x d h τ W base s [] items t.heap t ys events tested picked k ∧
      Ledger (Mixed.Sweep.sites items) ⟨[],ys,tested,picked⟩ k ∧ events.length ≤ 2*picked ∧
      Contact.Log t.heap events ∧ Split t.heap (Emit.eventHeap events) rest ∧
      Region rest base (ids ++ ys.flatMap SiteData.ids ++ dividers events) := by
  obtain ⟨t,a',b',w,r',frame,ys,events,r,p,k,go,done,hist⟩ :=
    dispatch_loop pre data access search W a b old scratch ok cap
  have eq : t.heap = frame := done.region.unique_base
    ⟨by simp [Mixed.Sweep.sites],by simp [Mixed.Sweep.sites],by simp [Mixed.Sweep.sites],fun _ _ rd => rd⟩ |>.symm
  subst frame
  obtain ⟨ids,rows⟩ := hist.legacy.inventory
  rw [added,List.append_assoc] at rows
  obtain ⟨rest,sp,kept⟩ := done.log.prefix_split (events:=events) (prior:=[]) rows
  rw [List.append_nil] at done
  exact ⟨t,a',b',w,r',ys,events,r,p,k,ids,rest,go,sweep_audit go,done.head,done.zero,done.events,
    hist,hist.legacy.payment.1,hist.legacy.payment.2,done.log,sp,kept⟩



end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
