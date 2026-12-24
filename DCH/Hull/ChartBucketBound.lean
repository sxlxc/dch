module

public import DCH.Hull.ChartBucketStream
public import DCH.IntervalTree.TransactionBudget
import Mathlib.Tactic

/-! Price the comparisons on the historical tree by the real epoch's
endpoint bound. The ownership tests in this pass are charged only for
the actual reports, and not once per line in the report. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic (Report)
open Batch (Edits atExtra Extras)
open Maintenance
open scoped Classical

def Capacity (c : Config) (epoch : Epoch) :=
  ∀ᶠ η in PositiveLimit,(epoch.real c.tag η).endpoints.root.forget.keys.length≤2^(c.exponent+6)

def cost (N j reports lines failed : ℕ) :=
  reports*((2*N+27)*(20*j+1)+92)+
  lines*((6*Write.ordinary N+58)*logBudget j)+
  failed*(Write.deletion*(j^4*logBudget (j^4)))+6

variable {c : Config} {epoch : Epoch} {ticket : Point→ℕ}
variable {N : ℕ} {rs : List Report}

theorem search_bound (large : 256≤c.exponent) (room : Capacity c epoch)
    {r : Report} (valid : Packet.Available c epoch ticket r) (N : ℕ) :
    Locate.clock N c epoch r.lo r.hi≤(2*N+27)*(20*c.exponent+1)+17 := by
  obtain ⟨η,⟨p,⟨visible⟩⟩,le,eq⟩ :=
    (valid.and (room.and (Sentinels.Symbolic.location_real c.tag epoch r.lo r.hi).2)).exists
  let v := p.state
  let report := r.real visible.transform c.tag η
  have lim := r.range_extents c.tag η visible.transform visible.ordered
  have lo : Sentinels.encode report.range.lo=r.lo.value c.tag η := by
    rw [show report.range.lo=_ from lim.1,Sentinels.Symbolic.Leaf.encode_raw]
  have hi : Sentinels.encode report.range.hi=r.hi.value c.tag η := by
    rw [show report.range.hi=_ from lim.2,Sentinels.Symbolic.Leaf.encode_raw]
  have left : Sentinels.encode report.range.lo∈v.shadow.endpoints.root.forget.keys := lo ▸ visible.lower
  have right : Sentinels.encode report.range.hi∈v.shadow.endpoints.root.forget.keys := hi ▸ visible.upper
  rw [v.state] at le
  have bill := search_overhead large v.shadow v.sound.tree v.sound.fields le v.tag [report]
    (by intro x hx;obtain rfl := List.mem_singleton.mp hx;exact ⟨left,right⟩)
  have match_ :
      (Maintenance.location v.shadow (Sentinels.encode report.range.lo) (Sentinels.encode report.range.hi)).time=
        (Locate.location c epoch r.lo r.hi).clock := by
    rw [lo,hi]
    rw [v.state] at eq
    exact congrArg Cslib.Algorithms.Lean.TimeM.time eq
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,reportHandles,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.length_map,List.length_cons,List.length_nil,match_] at bill
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (show (Locate.location c epoch r.lo r.hi).clock≤
    20*c.exponent+1 by omega)) _

theorem searches_bound (large : 256≤c.exponent) (room : Capacity c epoch)
    (valid : Available c epoch ticket rs) (N : ℕ) :
    searches N c epoch rs ≤ rs.length*((2*N+27)*(20*c.exponent+1)+17) := by
  induction rs with
  | nil => simp [searches]
  | cons r rs ih =>
    have visible : Packet.Available c epoch ticket r := valid.mono fun _ h =>
      ⟨h.choose,h.choose_spec r List.mem_cons_self⟩
    have rest := ih (valid.mono fun _ h => ⟨h.choose,fun x hx => h.choose_spec x (.tail _ hx)⟩)
    change Locate.clock N c epoch r.lo r.hi+searches N c epoch rs≤_
    rw [List.length_cons,Nat.add_one_mul]
    have := search_bound large room visible N
    omega

theorem regular (N j : ℕ) :
    Write.ordinary N*logBudget (j^4)+22+36 ≤ (6*Write.ordinary N+58)*logBudget j := by
  have pos : 1≤logBudget j := Nat.le_add_right 1 _
  have small := logBudget_power j 4
  have factor := Nat.mul_le_mul_left (Write.ordinary N) (show logBudget (j^4)≤6*logBudget j by omega)
  have slack := Nat.mul_le_mul_left 58 pos
  rw [Nat.add_mul,Nat.mul_assoc,mul_left_comm]
  linarith only [factor,slack]

theorem bound {n x f s a b j N : ℕ}
    (calls : s≤n*((2*N+27)*(20*j+1)+17))
    (payment : a≤b+(x*(Write.ordinary N*logBudget (j^4)+22)+
      f*(Write.deletion*(j^4*logBudget (j^4))))+(s+36*x+75*n+6)) :
    a≤b+cost N j n x f := by
  have per := Nat.mul_le_mul_left x (regular N j)
  rw [Nat.mul_add x _ 36,mul_comm x 36] at per
  unfold cost
  rw [Nat.mul_add n _ 92,mul_comm n 92]
  rw [Nat.mul_add n _ 17,mul_comm n 17] at calls
  omega

theorem paid {q fb h k m b e t initial accept} (large : 256≤c.exponent) (room : Capacity c epoch)
    (valid : Available c epoch ticket rs)
    (done : Packet.Done N c q fb epoch (schedule c epoch ticket rs) h k m b e t
      (searches N c epoch rs+36*(schedule c epoch ticket rs).length+75*rs.length+6) initial accept) :
    t+c.potential b (Batch.result c epoch (schedule c epoch ticket rs))≤
      c.potential m epoch+cost N c.exponent rs.length (schedule c epoch ticket rs).length
        (Batch.failures c epoch (schedule c epoch ticket rs)).length :=
  bound (searches_bound large room valid N) done.paid

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
