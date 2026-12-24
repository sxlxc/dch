module

public import DCH.Unified.Merger.PosState.MarkWalk
public import DCH.Unified.Merger.PosState.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Marks

def prepare : CertRefine.Program := .seq 8 (start.toRoutine 8)
  (.seq 8 (pass 0 1 false) (.seq 8 (pass 1 1 false) (pass 2 5 true)))

variable {d : Directory} {I : Inputs} {loc : LocatorTable} {root : ℕ}
  {f h a b : Rows 10} {s : Mem}

theorem links {xs : List Cell} {r : Row} (src : Copy.Source a (.report 1) xs)
    (chg : Changed a b) (free : root ∉ b) :
    Copy.Source (b.insert root r) (.report 1) xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨v,l,z,q⟩,_,tail⟩ := src
    obtain ⟨w,k,eq,_⟩ := chg.2 _ _ l
    have ne : c.addr ≠ root := fun e => free (e ▸ Finmap.mem_of_lookup_eq_some k)
    exact ⟨⟨w,(Finmap.lookup_insert_of_ne _ ne).trans k,
      (eq 0 (by decide) (by decide)).trans z,(eq 1 (by decide) (by decide)).trans q⟩,trivial,ih tail⟩

theorem prepare_runs {core : Rows 10} (rep : CoreRep d root I loc core)
    (inc : Seed.Contains core h) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (ds : DirStored10 d f I.points) (top : s.reg 9 = .ptr root) :
    ∃ t g n, prepare.Runs s t (40*volume I) (s.size+2*volume I) ∧
      Live d I.points f h n t g ∧ t.reg 9 = .ptr root ∧ n ≤ 2*volume I ∧
      SmallSideMerger.VisibleSet d g I I := by
  let u := (s.put 4 .nil).put 8 .nil
  have init : (start.toRoutine 8).Runs s u 3 s.size :=
    (Step.sound _ _ (by simp [start,Step.seqList,Step.exec,u])).1
  have live : Live d I.points f h 0 u f :=
    ⟨.empty,ds,heap.trans (rows_union_comm sep),fun i m k => sep i k m,rfl⟩
  obtain ⟨A,B,out,a,b,load,chg,sub,vis,_,free,rfl,src⟩ := rep.graph
  let row := directoryRow (head A) (head B) (head out)
  have lk : h.lookup root = some row := inc _ _ (Finmap.lookup_insert _)
  have lift {cs : List Cell} {i : Fin 10} (src : Copy.Source (b.insert root row) (.report i) cs) :
      Copy.Source h (.report i) cs := by
    apply reportSource_mono src
    intro c m
    obtain ⟨_,l,_⟩ := SmallSideMerger.read_base src c m
    exact (inc _ _ l).trans l.symm
  obtain ⟨pa,pb,_,_,bs,_⟩ := load.info
  obtain ⟨l,r,rfl,dis,x,y⟩ := load.parts
  have left := reportSource_mono (k:=r ∪ l) x.links (fun _ m =>
    Finmap.lookup_union_right (fun hit => dis _ hit (Finmap.mem_keys.mp (x.mem m))))
  have right := reportSource_mono (k:=r ∪ l) y.links
    (fun _ m => Finmap.lookup_union_left (Finmap.mem_keys.mp (y.mem m)))
  obtain ⟨v,g,one,av,pv,mv⟩ := pass_runs live false (lift (links left chg free)) x.based
    (by rw [pa];simp [Inputs.points];grind) (by simp +decide [u,Store.put,top]) lk 0
    (by simp [row,directoryRow])
  obtain ⟨w,k,two,aw,pw,mw⟩ := pass_runs av false (lift (links right chg free)) y.based
    (by rw [pb];simp [Inputs.points];grind) pv lk 1 (by simp [row,directoryRow])
  obtain ⟨t,z,three,at',pt,mt⟩ := pass_runs aw true (lift src) (fun c m => bs c (sub m))
    (by rw [vis];exact fun _ m => Tie.visible_point m) pw lk 2 (by simp [row,directoryRow])
  have la : A.length = I.left.length := by simpa using congrArg List.length pa
  have lb : B.length = I.right.length := by simpa using congrArg List.length pb
  have lo : out.length = I.visible.length := by simpa using congrArg List.length vis
  have sz := SmallSideMerger.visible_bound I
  have su : u.size = s.size := rfl
  have sv := one.output_size
  have sw := two.output_size
  refine ⟨t,z,_,(Routine.seq_runs 8 init (Routine.seq_runs 8 one (Routine.seq_runs 8 two three))).mono
    (by unfold volume;omega) (by unfold volume;omega),at',pt,by unfold volume;omega,?_⟩
  intro p m
  specialize mv p m
  specialize mw p m
  specialize mt p m
  rw [vis] at mt
  by_cases visp : p ∈ I.visible
  · simpa [visp,Bit] using mt
  rw [ite_eq_right visp] at mt
  rw [mt]
  rw [pb] at mw
  by_cases rgt : p ∈ I.right
  · simpa [visp,rgt,Bit] using mw
  rw [ite_eq_right rgt] at mw
  rw [mw]
  have lft : p ∈ I.left := by simpa [Inputs.points,rgt] using m
  simpa [visp,pa,lft,Bit] using mv

end Marks

end DCH.Unified.Merger.PosState
