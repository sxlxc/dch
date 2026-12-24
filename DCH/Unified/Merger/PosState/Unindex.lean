module

public import DCH.Unified.Merger.PosState.MarkCore
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Shrink
open SmallSideMerger Release

def unindex : CertRefine.Program := .seq 8 (start.toRoutine 8)
  (.seq 8 (rCopy 8 2) (.seq 8 (Scrub.pass 0) (Scrub.pass 7)))

variable {d : Directory} {I : Inputs} {loc : LocatorTable} {root : ℕ}
  {f h a b : Rows 10} {s : Mem} {A B : List Cell}

private theorem washed (load : Loaded d I A B a) (chg : Changed a b)
    (i : ℕ) (m : i ∈ b) :
    (b.lookup i).map (Scrub.wash .nil i) = a.lookup i := by
  obtain ⟨v,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (chg.1 ▸ Finmap.mem_keys.mpr m : i ∈ a.keys))
  obtain ⟨r,k,eq,_⟩ := chg.2 _ _ l
  have blank := SmallSideMerger.spare_scan load chg
  have zero : v 5 = .nil ∧ v 6 = .nil := by
    obtain ⟨left,right,rfl,dis,x,y⟩ := load.parts
    have part {g : Rows 10} {cs ps tag} (z : ChainRep d tag ps cs g)
        (lg : g.lookup i = some v) : v 5 = .nil ∧ v 6 = .nil := by
      obtain ⟨c,mc,rfl|⟨n,e⟩⟩ := z.cover _ (Finmap.mem_of_lookup_eq_some lg)
      · obtain ⟨j,w,rd,_⟩ := z.rows _ mc
        rw [Option.some.inj (lg.symm.trans rd)];exact ⟨rfl,rfl⟩
      obtain ⟨j,w,rd,cache⟩ := z.rows _ mc
      have key := congrFun (Option.some.inj (e.symm.trans rd)) 2
      simp [locatorRow] at key
      subst i
      rw [Option.some.inj (lg.symm.trans cache)];exact ⟨rfl,rfl⟩
    by_cases mr : i ∈ right
    · rw [Finmap.lookup_union_left mr] at l;exact part y l
    rw [Finmap.lookup_union_right mr] at l;exact part x l
  rw [k,l,Option.map_some]
  congr 1
  funext j
  by_cases five : j = 5
  · simp +decide [Scrub.wash,five,blank.four _ _ k (by simp),zero.1]
  by_cases six : j = 6
  · simp [Scrub.wash,six,zero.2]
  exact (Scrub.wash_same _ _ five six).trans (eq _ five six)

theorem unindex_runs (rep : CoreRep d root I loc h) (heap : s.heap = h ∪ f)
    (sep : h.Disjoint f) (top : s.reg 9 = .ptr root) :
    ∃ t A B a vs, unindex.Runs s t (28*volume I) s.size ∧
      t.heap = a ∪ f ∧ a.Disjoint f ∧ Loaded d I A B a ∧ t.reg 0 = head A ∧
      t.reg 7 = head B ∧ t.reg 8 = .nil ∧ vs ⊆ A ++ B ∧
      vs.map Cell.point = I.visible ∧ loc = table vs := by
  obtain ⟨A,B,out,a,b,load,chg,sub,vis,tab,free,rfl,_⟩ := rep.graph
  obtain ⟨u,go,_,pa,pb,z,hu⟩ := start_runs s top heap free sep
  obtain ⟨ta,tb,eq,nd⟩ := reachable load chg
  obtain ⟨na,nb,ab⟩ := List.nodup_append.mp nd
  have df : b.Disjoint f := fun _ m => sep _ (Finmap.mem_insert.mpr (.inr m))
  let v := u.put 2 (u.reg 8)
  obtain ⟨w,g,one,hw,keep,kg,rg⟩ := Scrub.pass_runs (s:=v) (j:=0) (top:=.nil)
    hu df ta na (by simp [v,Store.put,pa]) (by simp [v,Store.put,z]) (by simp +decide [v,Store.put,z])
  have dg : g.Disjoint f := by rwa [rows_disjoint_iff_keys,kg,← rows_disjoint_iff_keys]
  have kb : Thread g (cache b) B := tb.lift (fun i m => by
    rw [rg,ite_eq_right (fun e => ab _ e _ m rfl)])
  obtain ⟨t,y,two,ht,save,ky,ry⟩ := Scrub.pass_runs (j:=7) (top:=.nil) hw dg kb nb
    (by rw [keep 7 (by decide) (by decide) (by decide)];exact pb)
    (by rw [keep 2 (by decide) (by decide) (by decide)];exact z)
    (by rw [keep 8 (by decide) (by decide) (by decide)];exact z)
  have ya : y = a := by
    apply Finmap.ext_lookup
    intro i
    by_cases mi : i ∈ b
    · have is := List.mem_toFinset.mp (eq.symm ▸ Finmap.mem_keys.mpr mi)
      rw [ry,rg]
      rcases List.mem_append.mp is with xa|xb
      · rw [ite_eq_right (fun e => ab _ xa _ e rfl),ite_eq_left xa]
        exact washed load chg i mi
      rw [ite_eq_left xb,ite_eq_right (fun e => ab _ e _ xb rfl)]
      exact washed load chg i mi
    have no : i ∉ b.keys := fun e => mi (Finmap.mem_keys.mp e)
    rw [Finmap.lookup_eq_none.mpr (by rw [← Finmap.mem_keys,ky,kg];exact no),
      Finmap.lookup_eq_none.mpr (by rw [← Finmap.mem_keys,← chg.1];exact no)]
  subst y
  obtain ⟨la,lb,_⟩ := load.info
  have x : A.length = I.left.length := by simpa using congrArg List.length la
  have y : B.length = I.right.length := by simpa using congrArg List.length lb
  have sv : v.size = u.size := rfl
  have su := go.output_size
  have sw := one.output_size
  refine ⟨t,A,B,a,out,(Routine.seq_runs 8 go (Routine.seq_runs 8 (rCopy_runs u 8 2)
    (Routine.seq_runs 8 one two))).mono (by unfold volume;omega) (by omega),ht,
    by rwa [rows_disjoint_iff_keys,ky,← rows_disjoint_iff_keys],load,?_,?_,?_,sub,vis,tab⟩
  all_goals rwa [save _ (by decide) (by decide) (by decide),
    keep _ (by decide) (by decide) (by decide)]

end Shrink

end DCH.Unified.Merger.PosState
