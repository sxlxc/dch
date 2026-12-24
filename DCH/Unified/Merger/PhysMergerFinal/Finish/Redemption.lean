module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ForwardBalance
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Publication
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DirectOwner
import Mathlib.Tactic

/-! The paid traversal also funds the final splice and spine work.
The supplement is a second copy of the same point and column potential.
Its coefficient depends only on the fixed program constants. -/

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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open Start.Bridge (Taken Searches sorting)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

open Start.Refinement (preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical MergerCharges
open Mixed.Sweep (Wide)

variable {first : First a target elapsed τ}

open DCH.Merger.Physical BridgeCode
open PhysMergerStep Fusion Overlay
open DisjointCoreWindow.History

open MergerReplace

open CertRefine (credit credit_le)

namespace Traversal

variable {x : Data} {α β : ℕ} {u' : Name} {g : Heap}
  {w : SpineBack.Window} {plan : DisjointCoreBack.Plan}

def allowance (first : First a target elapsed τ) :=
  units I J xs + first.pass.picked + damage job τ

/-- The space charge counts only the renewal work. The machine can
take an independently large constant for non-allocating instructions. -/
def supplement (α β : ℕ) := β + backRate * (2 + α) + Selective.width * (1 + α)

def pricing (α β : ℕ) : Pricing :=
  let r := supplement α β
  ⟨balance (rate + r), depositRate (rate + r), timeRate rate + 104*r,
    fun _ ok x => creationBound _ ok _ x⟩

private theorem account {a f k z m n t u v r h c q : ℕ}
    (small : z ≤ m) (pay : t+v ≤ u + a*z + 0)
    (bill : f ≤ t + r*(m+n+k)) (drop : h+n+k ≤ c+103*z)
    (left : q ≤ v+r*h) :
    f+q ≤ u+r*c+(a+104*r)*m := by
  have one := Nat.mul_le_mul_left a small
  have two := Nat.mul_le_mul_left r (drop.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 103 small) c))
  ring_nf at one two bill ⊢
  omega

theorem settle_extra (edit : PerturbedEdit I K b p xs J G flip)
    (graph : Graph x root g) (logical : Logical x J G u')
    {m r : ℕ}
    (output : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      ∃ d : Passage first s y events div initial final work, d.Posted x ∧
        m ≤ frontTime xs + (elapsed + 1 + work) + r * allowance first) :
    m + balance (rate+r) J G x ≤ balance (rate+r) I K job.x +
      (timeRate rate + 104*r) * units I J xs := by
  have old := near (rate+r) edit.pivot.2.2.1 K job.x
  have all := (current job logical.legal).and
    (edit.geometry.and (job.post.links.and (logical.cert.and
      ((settled (rate+r) logical.legal G x).and output))))
  obtain ⟨τ,less,now,⟨step,_⟩,⟨_,geo,_⟩,cert,new,first,d,posted,cost⟩ :=
    (old.and_eventually all).exists
  obtain ⟨_,_,_,bill⟩ := charged first
  have trace := step_cost (ρ:=rate) (fee:=0) d now step geo graph cert posted
    (by rw [Nat.add_zero];exact bill)
  have drop := fall d step geo posted
  have more {x : Data} {J : Inputs} {G : Finset Point} :
      capital (rate+r) J G x τ = capital rate J G x τ + r * extra (painted τ J G) (marks τ x) := by
    rw [capital,capital,Nat.add_mul,Nat.add_assoc]
  rw [more] at less new
  unfold allowance at cost
  refine (account (n:=first.pass.picked) (k:=damage job τ) (r:=r)
    (v:=capital rate J G x τ) (u:=capital rate I K job.x τ)
    (h:=extra (painted τ J G) (marks τ x)) (c:=extra (painted τ I K) (marks τ job.x))
    (t:=frontTime xs + (elapsed+1+work)) (f:=m) (a:=timeRate rate)
    (Nat.le_add_right (1+xs.length) (I.report J).length)
    trace cost (drop.trans ?_) new).trans (Nat.add_le_add_right less _)
  omega

/-- The existing back budget leaves at least this much room for the
number of allocations per unit of local work. -/
theorem enough (small : α ≤ 100000) : 512*α ≤ 3*C_back := by
  have low : 4096*backRate ≤ basePrice := by
    apply le_trans _ (MergerReplace.allowance _).property
    omega
  have pos : 4996 ≤ backRate := by
    unfold backRate queueRate renewalRate
    omega
  unfold C_back
  omega

private theorem remaining (edit : PerturbedEdit I K b p xs J G flip) :
    (I.report J).length ≤ volume I + xs.length := by
  cases edit with
  | flip =>
    have empty : I.report I = [] := by
      rw [Inputs.report,List.filter_eq_nil_iff]
      intro z n
      simp [n]
    simp [empty]
  | replace ok _ edit gone => exact TieBookWrapper.reportSize (TieBookWrapper.afterSub ok edit gone)

theorem bounded (d : Passage first s y events div initial final work)
    (edit : PerturbedEdit I K b p xs J G flip) (step : PaintedStep first) {c : SpineCore.Columns}
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c)
    (posted : d.Posted x) (pad : TieBookWrapper.Padded I (painted τ I K)) :
    allowance first ≤ 512*(volume I + xs.length) := by
  have drop := fall d step geo posted
  have bound := extra_small (painted τ I K) (marks τ job.x)
  rw [pad.left,pad.right] at bound
  have size := remaining edit
  unfold allowance units
  unfold TieBookWrapper.volume at *
  unfold factor at bound
  omega

private theorem space {m : ℕ} {qs rs}
    (cost : plan.units qs rs ≤ α * m)
    (le : m ≤ 512 * (volume I + xs.length))
    (room : 512*α ≤ 3*C_back) :
    plan.left.space + plan.right.space ≤ 6*C_back*(volume I + xs.length) := by
  have est := cost.trans (Nat.mul_le_mul_left α le)
  rw [← Nat.mul_assoc,Nat.mul_comm α 512] at est
  have cap := est.trans (Nat.mul_le_mul_right _ room)
  rw [Nat.mul_assoc] at cap
  rw [Nat.mul_assoc]
  unfold DisjointCoreBack.Plan.units renewalSize at cap
  unfold Slab.Plan.space
  omega

private theorem costs {n u p v g h t r f a b : ℕ}
    (one : 1 ≤ u) (small : u ≤ n)
    (spend : p ≤ α*n) (visit : v ≤ α*n)
    (join : g+h ≤ a * (2*u + p)) (refresh : r+1 ≤ b * (1+v))
    (start : f ≤ t + β*n) :
    f+h+(g+1+r) ≤ t+(β+a*(2+α)+b*(1+α))*n := by
  have j := join.trans (Nat.mul_le_mul_left a
    (show 2*u+p ≤ (2+α)*n by rw [Nat.add_mul];omega))
  have k := refresh.trans (Nat.mul_le_mul_left b
    (show 1+v ≤ (1+α)*n by rw [Nat.add_mul,Nat.one_mul];omega))
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc a,Nat.mul_assoc b]
  omega

theorem redeem (edit : PerturbedEdit I K b p xs J G flip)
    (graph : Graph x root g) (logical : Logical x J G u')
    {P : Invariant} {front phase scale : ℕ} {run : Join plan}
    (price : P.pricing = pricing α β) (room : 512*α ≤ 3*C_back)
    (short : plan.events.length ≤ 2*xs.length+12)
    (output : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      ∃ d : Passage first s y events div initial final work, d.Posted x ∧
        plan.units run.qs run.rs ≤ α * allowance first ∧
        Selective.visits w ≤ α * allowance first ∧
        front + phase ≤ frontTime xs + (elapsed+1+work) + β * allowance first) :
    Redeemed P I J G p xs (P.pricing.balance I K job.x) front phase plan run w x scale := by
  right
  rw [price]
  constructor
  · have all := (TieBookWrapper.padded edit.pivot.2.2.1 K).and
      (edit.geometry.and (job.post.links.and output))
    obtain ⟨τ,pad,⟨step,_⟩,⟨_,geo,_⟩,first,d,post,cost,_⟩ := all.exists
    exact space cost (bounded d edit step geo post pad) room
  apply le_trans _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ C_back)) _)
  apply settle_extra edit graph logical (a:=a) (target:=target) (elapsed:=elapsed)
    (s:=s) (y:=y) (events:=events) (div:=div) (initial:=initial) (final:=final)
    (work:=work) (r:=supplement α β)
  filter_upwards [output] with τ history
  obtain ⟨first,d,post,spend,visit,start⟩ := history
  refine ⟨first,d,post,?_⟩
  exact costs (by unfold units;omega) (by unfold allowance;omega) spend visit
    (joined_work run.joined p I J short) (Selective.linear w) start

/-- A direct visit count is sufficient when the refresh work has already
been debited by `redeem`. The two lane identifications are still required. -/
theorem locality (logical : Logical x J G u')
    (west : (w.cuts false).mid.map Loc.addr = plan.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = plan.right.vs.map Loc.addr) :
    Locality x w I J G xs plan w.visits := by
  refine ⟨west,east,?_⟩
  filter_upwards [logical.cert] with τ cert
  have count (d : Bool) : Covered x w τ (painted τ J G) d (w.clipped d).length := by
    have spacing := (cert.directions (!d)).spaced
    rw [Bool.not_not] at spacing
    obtain ⟨Q,X,_,_,gaps⟩ := spacing
    refine ⟨_,gaps,?_⟩
    generalize w.clipped d = vs
    induction vs with
    | nil => exact .empty
    | cons v vs ih =>
      rw [List.length_cons,Nat.add_comm]
      exact .edge ih
  refine ⟨_,_,count false,count true,?_⟩
  have l := congrArg List.length west
  have r := congrArg List.length east
  simp only [List.length_map] at l r
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold units;omega))
  unfold SpineBack.Window.visits
  omega

/-- The regular edit invariant combines the physical contact index,
the two chord laws, and the guard colors with the traversal price. -/
def indexed (α β : ℕ) : Invariant :=
  ⟨fun x I K => historical.holds x I K ∧ x.Unanchored ∧
    (∀ d i dir, x.jump d i dir = none) ∧ DisjointCoreCreate.Boundaries x ∧ FirmTrees x,
    fun l h f clean nil ends firm => ⟨historical.start l h f clean nil ends firm,clean,nil,ends,firm⟩,pricing α β⟩

end Traversal

end DCH.Unified.Merger.PhysMergerFinal.Finish
