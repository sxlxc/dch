module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Resume
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical



def finishWhole := Routine.seq gReg ((Step.copy 25 srcItem).toRoutine gReg) inside

def finishExtract : Code :=
  Routine.branch (.equal srcItem (lo rNull)) finishWhole resumeRim

def subtreeCost := insideCost * 4 + resumeCost + 3

theorem finishExtract_runs {s : Mem} {a f : Rows} {pre suf : List Item} {p phi q h : ℕ}
    {m : Item} {v : NTree h}
    (hm : Tree24Model p (pre ++ m :: suf) phi a)
    (ex : Extracted (pre ++ m :: suf) v.inOrder q f s.base) (mem : m ∈ v.inOrder)
    (gp : s.reg 25 = .ptr m.addr)
    (sz : s.size ≤ f.keys.card + 2*(pre.length + (m :: suf).length)) :
    ∃ t z k, finishExtract.Runs s t k (f.keys.card + 2*(pre.length + (m :: suf).length) + 2) ∧
      Divided pre (m :: suf) z f t ∧
      k + C_pot_split * z ≤ C_pot_split * q + subtreeCost * (1+h) := by
  rcases ex with ⟨nil,gn,eq,b,root,hh,df,gr,model⟩|⟨xs,n,ys,ap,ord,side⟩
  · let u := s.put srcItem (s.reg 25)
    have init : (Step.copy 25 srcItem).exec s = some u := rfl
    obtain ⟨t,z,k,run,d,_,cost⟩ := inside_runs (s := u) model hh df gr gp
    have st := Routine.seq_runs gReg ((Step.copy 25 srcItem).sound gReg init).1 run
    have test : s.reg srcItem = s.reg (lo rNull) := nil.trans gn.symm
    have br := Routine.branch_runs (P := finishWhole) (Q := resumeRim)
      (c := .equal srcItem (lo rNull)) (b := true) (by simp [Comparison.target,test]) st
    refine ⟨t,z,_,br.mono le_rfl ?_,d,?_⟩
    · change max s.size (max (s.size + 0) _) ≤ _; omega
    · have dom := Nat.mul_le_mul_left insideCost
        (branchLog v (n := (pre ++ m :: suf).length) (by rw [eq]; omega))
      change 1 + 1 + k + 1 + _ ≤ _
      rw [subtreeCost,Nat.add_mul,Nat.add_mul,Nat.mul_assoc insideCost,Nat.mul_add 3]; omega
  · obtain ⟨_,_,_,eq,nd,sort,_⟩ := hm
    have dup := List.Nodup.of_map Item.addr (List.nodup_append.mp nd).1
    rw [eq] at dup
    obtain ⟨t,z,k,run,d,cost⟩ := resumeRim_runs ap gp ord side mem dup sort sz
    have ne : s.reg srcItem ≠ s.reg (lo rNull) := by
      change s.base.reg rItem ≠ s.base.reg rNull
      rw [ap.item,ap.nil]; simp
    have br := Routine.branch_runs (P := finishWhole) (Q := resumeRim)
      (c := .equal srcItem (lo rNull)) (b := false) (by simp [Comparison.target,ne]) run
    refine ⟨t,z,_,br.mono le_rfl (max_le (by omega) le_rfl),d,?_⟩
    rw [subtreeCost,Nat.add_mul,Nat.add_mul,Nat.mul_add 3]; omega
