module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WalkPorts
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Walk
open FingerTree24SplitJoin (Rep)
open SplitterIO (Entries)

def walkSiteRoutine (back : Bool) : Machine :=
  .seq (port 27) (embed (Walk.load.toRoutine 27))
    (.seq (port 27) (walkThroughRoutine back) (Walk.store.toRoutine (port 27)))

variable {s : State} {z : SiteData} {p q l r : Word} {back : Bool} {pre xs : Entries}
    {x : ℝ × Word} {f : Heap} {n : ℕ} {vs : List Loc} {ks : List ℝ}

theorem walkSiteRoutine_runs (pos : (low s).reg 0 = .ptr z.addr)
    (head : f.lookup z.addr = some (siteRow z p q l r))
    (cursor : saved s anchor = .ptr z.addr) (target : saved s (arg 7) = x.2)
    (live : x.2 ≠ .nil) (first : ∀ y ∈ pre, y.2 ≠ x.2)
    (rep : Rep z.handle p q z.entries n z.storage) (part : Split s.heap z.storage f)
    (phi : z.splitterPhi = fastSplitter.openPhi z.entries n)
    (cut : z.entries = traversal back (pre ++ x::xs)) (len : z.keys.length = z.inner.length)
    (rest : ks.zip (vs.map fun v => Word.ptr v.cache) = traversal back xs)
    (size : ks.length = vs.length) :
    ∃ t k a b m g,
      let y := trim z vs ks a (fastSplitter.openPhi (traversal back xs) m) g
      ∃ d, (walkSiteRoutine back).Runs s t k s.size ∧ saved t = saved s ∧
        (low t).reg 0 = .ptr y.addr ∧
        Split t.heap g (f.insert y.addr (siteRow y b d l r (saved s (arg 8)))) ∧
        Rep y.handle b d y.entries m g ∧
        y.inner.length + (pre.length+1) = z.inner.length ∧
        k + 32 + coreOracleCost * (pre.length+1) + siteReserve y ≤ siteReserve z := by
  obtain ⟨u,one,bank,heap,root,i,j,nil⟩ := load_runs pos ((swapSplit part).read head)
  rw [← root,← i,← j,cut] at rep
  obtain ⟨v,k,m,g,two,keep,sp,tree,_,_,fee⟩ := walkThroughRoutine_runs (s:=u) rep
    (heap.symm ▸ part) (by rw [bank,target]) (by rw [nil];exact live.symm) first
  have same := keep.trans bank
  obtain ⟨t,three,kp,ptr,h⟩ := store_runs (s:=v) (by rw [same,cursor]) ((swapSplit sp).read head)
    vs ks (fastSplitter.openPhi (traversal back xs) m) g
  rw [same] at h
  have eq : (traversal back (pre ++ x::xs)).length = z.inner.length := by
    rw [← cut];simp [SiteData.entries,len]
  have rem : (traversal back xs).length = vs.length := by rw [← rest];simp [size]
  refine ⟨t,_,(low v).reg 0,(low v).reg 24,m,g,(low v).reg 25,
    (Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono le_rfl
      (by have := one.output_size;have := two.output_size;omega),kp.trans same,ptr,?_,?_,?_,?_⟩
  · rw [h]
    exact swapSplit ((swapSplit sp).insert
      (fun m => sp.sep _ m (Finmap.mem_of_lookup_eq_some head)) _)
  · change Rep _ _ _ (ks.zip (vs.map fun v => Word.ptr v.cache)) _ _
    rwa [rest]
  · cases back <;> simp [traversal] at eq rem <;> change vs.length + _ = _ <;> omega
  unfold walkReserve at fee
  rw [eq,rem,← cut,← phi] at fee
  change 7+1+(k+1+9) + 32 + _ + (rate_sp * fastSplitter.openPhi (traversal back xs) m +
    I_walk * vs.length) ≤ rate_sp * z.splitterPhi + I_walk * z.inner.length
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
