module
public import DCH.Unified.Merger.SplitterFast.Execute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


variable {s : Mem} {xs : List Item} {a f : Rows} {p m cost : ℕ}
  {c : ProtectedColoring xs.length} {o : Program}

theorem round_runs (world : World s xs a f p c o cost) (live : Live xs a s.reg c m) :
    ∃ t k, Run (roundCode o) s t k s.size ∧ World t xs a f p c o cost ∧
      Result xs a t.reg c m ∧ k+2 ≤ (1+cost)*K_step := by
  obtain ⟨l,r,g⟩ := live
  obtain ⟨b,eq,sol⟩ := round_ok g
  obtain ⟨t,go,w,res⟩ := execute sol world (fun _ _ => rfl) ⟨l,r,g⟩
  have le := Nat.mul_le_mul_left (1+cost) (plan_bound b)
  rw [Nat.mul_add] at le
  refine ⟨t,(1+cost)*(barriers (if b then downPlan else climbPlan)).fee+1,?_,w,res,?_⟩
  · cases b
    · exact (Run.no (i:=6) (j:=28) (by norm_num [eq,mode,world.tree.unit]) go).mono le_rfl (by omega)
    · exact (Run.yes (eq.trans world.tree.unit.symm) go).mono le_rfl (by omega)
  · omega

def search (o : Program) := loop (roundCode o)

theorem search_runs (world : World s xs a f p c o cost) (live : Live xs a s.reg c m)
    (flag : s.reg 29 ≠ .nil) :
    ∃ t j k, Run (search o) s t k s.size ∧ World t xs a f p c o cost ∧
      Terminal xs a t.reg c j ∧
      k + (1+cost)*closedSinglePhi xs.length p j ≤
        (1+cost)*(closedSinglePhi xs.length p m + K_step + 1) := by
  suffices ∀ fuel, 4*xs.length+4 ≤ m+fuel →
      ∃ t j k, Run (search o) s t k s.size ∧ World t xs a f p c o cost ∧
        Terminal xs a t.reg c j ∧
        k + (1+cost)*closedSinglePhi xs.length p j ≤
          (1+cost)*(closedSinglePhi xs.length p m + K_step + 1) from this _ (Nat.le_add_left _ _)
  intro fuel
  induction fuel generalizing s m
  all_goals
    intro le
    obtain ⟨v,w,run,g,res,fee⟩ := round_runs world live
    have ne : s.reg 29 ≠ s.reg 27 := by rw [world.tree.null];exact flag
    have vs : v.size ≤ s.size := Full.Run.output run
    rcases res with ⟨halt,out⟩|⟨more,h⟩
    · have done_ := doneLoop (body:=roundCode o) (halt.trans g.tree.null.symm)
      refine ⟨v,m,_,(moreLoop ne run done_).mono le_rfl (by omega),g,out,?_⟩
      rw [Nat.mul_add,Nat.mul_add];omega
    obtain ⟨l,r,b⟩ := h
    have bound := b.bound.1
  · omega
  rename_i fuel ih
  obtain ⟨t,j,k,tail,w',out,paid⟩ := ih g ⟨l,r,b⟩ more (by omega)
  refine ⟨t,j,_,(moreLoop ne run tail).mono le_rfl (by omega),w',out,?_⟩
  have dec : closedSinglePhi xs.length p (m+1)+K_step = closedSinglePhi xs.length p m := by
    have enough := funded bound
    rw [Nat.mul_succ] at enough
    rw [closedSinglePhi,closedSinglePhi,Nat.mul_succ];omega
  rw [dec] at paid
  rw [Nat.mul_add] at paid
  rw [Nat.mul_add,Nat.mul_add]
  omega
