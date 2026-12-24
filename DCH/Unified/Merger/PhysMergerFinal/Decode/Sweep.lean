module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.History
import Mathlib.Tactic

/-! Complete the marked sweep over the original worklist and split off
the event log. The output stack is recorded in the execution history. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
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

open DCH.Unified.JoinDelete Refine.Stationary
open Mixed (Ledger)
open Mixed.Sweep (Input load get)

variable {d : Bool} {limit : ℕ}

theorem dispatch_loop (pre : Input x d τ h base s items prior)
    (data : ScanData x (!d) τ h S T H loc) (access : Contact.AccessPath x (!(!d)) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!(!d)))
    (search : Bool → Update.Query)
    (W : EdgeWindows S (discretize T H)) (a b : Contact.Bank) (old : Word)
    (cap : s.size + (items.map Item.extra).sum ≤ limit) :
    ∃ t a' b' w frame ys fresh tested picked k,
      (sweep d).Runs (load s a b old) (load t a' b' w) k limit ∧
      Input x d τ h frame t ([] : List (Item S T H)) (fresh ++ prior) ∧
      History x d h τ W base s prior items frame t ys fresh tested picked k := by
  induction items generalizing s base prior a b old with
  | nil =>
    have halt : (load s a b old).reg cur = (load s a b old).reg stop := by
      rw [show cur = Mixed.Sweep.reg (port 0) from rfl,show stop = Mixed.Sweep.reg (slot (arg 9)) from rfl,get,get]
      exact pre.head.trans pre.zero.symm
    exact ⟨s,a,b,old,base,[],[],0,0,1,(whileNeq_done halt).mono le_rfl
      ((Nat.le_add_right ..).trans cap),pre,.stop⟩
  | cons item items ih =>
    obtain ⟨v,c,e,u,frame,ys,fresh,r,p,k,one,next,record,kept⟩ := dispatch pre data access exactRows search W a b old
    rw [List.map_cons,List.sum_cons,←Nat.add_assoc] at cap
    have le := (Nat.le_add_right ..).trans cap
    have sz : v.size ≤ s.size + item.extra := one.output_size
    obtain ⟨t,a',b',w,last,zs,later,q,m,n,more,done,hist⟩ :=
      ih next c e u ((Nat.add_le_add_right sz _).trans cap)
    have ne : (load s a b old).reg cur ≠ (load s a b old).reg stop := by
      rw [show cur = Mixed.Sweep.reg (port 0) from rfl,show stop = Mixed.Sweep.reg (slot (arg 9)) from rfl,get,get]
      rw [pre.head,←reg_saved,pre.zero];simp [Mixed.Sweep.sites,front,optPtr]
    refine ⟨t,a',b',w,last,zs++ys,later++fresh,r+q,p+m,k+2+n,?_,by rw [List.append_assoc];exact done,
      .step record hist kept⟩
    exact (whileNeq_step ne one more).mono le_rfl (max_le
      (max_le (one.input_size.trans le) le) (max_le (sz.trans le) le_rfl))

theorem sweep_runs (pre : Input x d τ h base s items [])
    (data : ScanData x (!d) τ h S T H loc) (access : Contact.AccessPath x (!(!d)) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!(!d)))
    (search : Bool → Update.Query)
    (W : EdgeWindows S (discretize T H)) (a b : Contact.Bank) (old : Word)
    (cap : s.size + (items.map Item.extra).sum ≤ limit) :
    ∃ t a' b' w ys events tested picked k ids rest,
      (sweep d).Runs (load s a b old) (load t a' b' w) k limit ∧
      SweepAudit (sweep d) (load s a b old) (load t a' b' w) k limit ∧
      t.reg (port 0) = .nil ∧ saved t (arg 9) = .nil ∧ saved t (Emit.source 3) = headE events ∧
      History x d h τ W base s [] items t.heap t ys events tested picked k ∧
      Ledger (Mixed.Sweep.sites items) ⟨[],ys,tested,picked⟩ k ∧ events.length ≤ 2*picked ∧
      Contact.Log t.heap events ∧ Split t.heap (Emit.eventHeap events) rest ∧
      Region rest base (ids ++ ys.flatMap SiteData.ids ++ dividers events) := by
  obtain ⟨t,a',b',w,frame,ys,events,r,p,k,go,done,hist⟩ :=
    dispatch_loop pre data access exactRows search W a b old cap
  have eq : t.heap = frame := done.region.unique_base
    ⟨by simp [Mixed.Sweep.sites],by simp [Mixed.Sweep.sites],by simp [Mixed.Sweep.sites],fun _ _ rd => rd⟩ |>.symm
  subst frame
  obtain ⟨ids,rows⟩ := hist.inventory
  rw [added,List.append_assoc] at rows
  obtain ⟨rest,sp,kept⟩ := done.log.prefix_split (events:=events) (prior:=[]) rows
  rw [List.append_nil] at done
  exact ⟨t,a',b',w,ys,events,r,p,k,ids,rest,go,sweep_audit go,done.head,done.zero,done.events,
    hist,hist.payment.1,hist.payment.2,done.log,sp,kept⟩



end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
