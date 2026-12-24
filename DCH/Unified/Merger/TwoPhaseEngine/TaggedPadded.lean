module
public import DCH.Unified.Merger.TwoPhaseEngine.TaggedSlots
public import DCH.Unified.Merger.TwoPhaseEngine.TaggedTree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

namespace TaggedBuild
open TaggedLane ColumnRay
variable {t : State} {lane pre vs post : List Loc} {j : PointerBridgeSearch.Links}

def buildPadded : Machine := .seq (port 27) prepare buildRoutine
def lifetime : Machine := .seq (port 27) buildPadded releasePaddedRoutine
def rate := buildRate + 3*sizeRate + 65

def Built (t : State) (vs : List Loc) :=
  ∃ y h q k, buildPadded.Runs t y k (t.size+C_col_space*(1+vs.length)) ∧
    Hardware.Audited buildPadded t y k (t.size+C_col_space*(1+vs.length)) ∧
    Split y.heap h t.heap ∧ Padded y vs q h ∧ k + reserve vs.length q ≤ rate*(1+vs.length)

theorem buildPadded_runs (legal : I.Legal) (src : lane.map Loc.point = source I G b)
    (path : Tagged t.heap lane j) (eq : lane = pre ++ vs ++ post)
    (ptr : (low t).reg 31 = after (vs ++ post)) (stop : (low t).reg 30 = after post) :
    Built t vs := by
  obtain ⟨l,m,r,p⟩ := lane_padding legal src (vs:=vs)
    (by rw [eq];exact (List.sublist_append_right pre vs).trans (List.sublist_append_left _ _))
  obtain ⟨u,g,peel,hu,pad,slots,a,c⟩ := prepare_runs path eq ptr stop p
  have e : lane = (pre++l) ++ m ++ (r++post) := by simp [eq,p.parts]
  obtain ⟨y,h,q,k,run,sp,save,tree,bill⟩ :=
    buildRoutine_runs (s:=u) (hu.symm ▸ path) e a c p.sorted
  have len : m.length ≤ vs.length := by simp [p.parts];omega
  have keep : bankRegs y = bankRegs u := funext fun _ => congrFun save _
  have go := (Routine.seq_runs (port 27) peel run).mono le_rfl
    (show _ ≤ t.size+C_col_space*(1+vs.length) by simp [Store.size,hu,C_col_space,len])
  refine ⟨_,_,_,_,go,Hardware.audited go,hu ▸ sp,⟨g,m,pad,by rw [keep];exact slots,tree⟩,?_⟩
  have bound := bill.trans (Nat.mul_le_mul_left buildRate (Nat.add_le_add_left len 1))
  have credit := reserve_linear vs.length q
  unfold reserve at bound
  rw [rate,Nat.add_mul,Nat.add_mul,Nat.mul_add (3*sizeRate)]
  omega

theorem Built.release (built : Built t vs) :
    ∃ y k, lifetime.Runs t y k (t.size+C_col_space*(1+vs.length)) ∧
      Hardware.Audited lifetime t y k (t.size+C_col_space*(1+vs.length)) ∧
      y.heap = t.heap ∧ k ≤ (rate+1+C_col_free)*(1+vs.length) := by
  obtain ⟨u,h,q,k,go,_,sp,tree,bill⟩ := built
  obtain ⟨y,free,hp⟩ := releasePaddedRoutine_runs tree sp.eq sp.sep
  have run := (Routine.seq_runs (port 27) go free).mono le_rfl (max_le le_rfl go.output_size)
  exact ⟨_,_,run,Hardware.audited run,hp,by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul];omega⟩

def start (t : State) (vs post : List Loc) :=
  (t.put (port 31) (after (vs++post))).put (port 30) (after post)

theorem slice_runs (legal : I.Legal) (src : lane.map Loc.point = source I G b)
    (path : Tagged t.heap lane j) (eq : lane = pre ++ vs ++ post) :
    Built (start t vs post) vs := by
  apply buildPadded_runs (t:=start t vs post) legal src path eq
  · rw [Fusion.reg_low]
    simp [start,Store.put,Fusion.ports (i:=31) (j:=30) (by decide)]
  rw [Fusion.reg_low];simp [start,Store.put]

end TaggedBuild
end DCH.Unified.Merger.TwoPhaseEngine
