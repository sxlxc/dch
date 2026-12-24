module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Ray
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open PerturbCmp DisjointCoreTwoPhase.Scan

def requeue : Machine := embed ((Step.write 0 9 1 : Splitter.Micro).toRoutine 27)

variable {s : State} {z : SiteData} {p q l r w stop : Word}

theorem requeue_runs {h : Heap} (cur : (low s).reg 0 = .ptr z.addr)
    (tail : (low s).reg 1 = w) (detached : s.heap = h.insert z.addr (siteRow z p q l r))
    (old : h.lookup z.addr = some (siteRow z p q l r w)) :
    ∃ t, requeue.Runs s t 1 s.size ∧ saved t = saved s ∧ t.heap = h ∧
      (low t).reg 0 = .ptr z.addr := by
  have row : Function.update (siteRow z p q l r) 9 w = siteRow z p q l r w := by
    funext j;fin_cases j <;> rfl
  have eq : h.insert z.addr (siteRow z p q l r w) = h := by
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = z.addr
    · rw [e,Finmap.lookup_insert,old]
    exact Finmap.lookup_insert_of_ne _ e
  let u : Splitter.Mem := ⟨(low s).reg,h⟩
  have ev : (Step.write 0 9 1 : Splitter.Micro).exec (low s) = some u := by
    have e : (low s).heap = _ := detached
    simp [Step.exec,cur,e,tail,row,eq,u]
  obtain ⟨t,go,out,k⟩ := embed_runs (Step.sound _ 27 ev).1
  exact ⟨t,go,k,congrArg Store.heap out,by rw [out];exact cur⟩

def rayStep (back : Bool) : Machine := .seq (port 27) popAndClassifyRoutine
    (.seq (port 27) requeue (rayRoutine back))

theorem rayStep_runs {back : Bool} {d : Line} {a : Loc} {b : Option Loc}
    {vs : List TaggedPoint} {x y : Word} {S T G τ} {c : PointCertificate S T G}
    (cur : (low s).reg 0 = .ptr z.addr)
    (lo : s.heap.lookup z.lo.addr = some (boundRow z.lo x))
    (hi : s.heap.lookup z.hi.addr = some (boundRow z.hi y))
    (input : RayInput s.heap z back d a b p q l r w stop vs)
    (geom : Geometry τ z back d a b c) :
    ∃ rt, let z' := finished z back d a b rt
    ∃ t k, (rayStep back).Runs s t k s.size ∧ saved t = saved s ∧
      (low t).reg 0 = .ptr z.addr ∧ field t.heap z.addr 9 = w ∧
      t.heap.lookup (boundary z' back).addr = some (boundRow (boundary z' back) stop) ∧
      t.heap.lookup d.addr = some (lineRow (record d a b rt)) ∧
      (boundary z' back).matches τ back (.selected c) ∧
      sliceLen t.heap (back,z') - 1 < sliceLen s.heap (back,z) ∧
      k + siteReserve z' + C_slice * (sliceLen t.heap (back,z') - 1) ≤
        siteReserve z + C_slice * sliceLen s.heap (back,z) + 127 := by
  obtain ⟨u,one,bank,heap,ptr,tail,_⟩ := popAndClassifyRoutine_runs cur input.scan.site lo hi
  obtain ⟨v,two,keep,hp,pos⟩ := requeue_runs ptr tail heap input.scan.site
  obtain ⟨rt,t,k,three,save,head,_,site,bound,line,match_,len,cost⟩ :=
    rayRoutine_runs pos (hp.symm ▸ input)
  refine ⟨rt,?_⟩
  intro z'
  rw [hp] at cost
  have sz := one.output_size
  have su := two.output_size
  obtain ⟨f,inc,_,_,_,path⟩ := input.scan.chain
  have before := sliceLen_eq input.scan.site input.scan.bound (path_mono path inc)
  refine ⟨t,_,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono
    le_rfl (by omega),save.trans (keep.trans bank),head,?_,bound,line,match_ geom,?_,by unfold z';omega⟩
  · rw [← show z'.addr = z.addr by unfold z'; cases back <;> rfl]
    rw [field,site];rfl
  rw [len,Nat.add_sub_cancel,before]
  cases vs with
  | nil =>
    obtain ⟨_,_,_,_,hit⟩ := input.source
    simp only [lastAt] at hit
    cases hit
  | cons v vs =>
    rw [rest,List.length_cons]
    split
    · exact Nat.lt_succ_of_le (rest_le ..)
    exact Nat.lt_succ_self _

end DCH.Unified.Merger.DisjointCoreTwoPhase
