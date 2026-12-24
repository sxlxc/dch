module

public import DCH.Unified.Merger.DirectLinks.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Start
open CertRefine.Release (ids Thread cache)

def Detail (d : Directory) (h : Rows 10) (side : Bool) (a : Site) :=
  Paint.Bare h a ∧ fieldAt h a.addr 2 = .ptr a.cache ∧
    SymbolicApply.TaggedPointRow h a.cache ⟨a.point,Seed.label side⟩ ∧
    ∀ r, h.lookup a.addr = some r → r 0 = .ptr (d.base a.point)

variable {d : Directory} {I : Inputs} {side : Bool} {h g raw b : Rows 10}
    {cs : List Cell} {nodes leaves : List ℕ} {k : Cell → ℕ}

theorem detail (rep : ChainRep d (Seed.label side) (I.side side) cs g)
    (sub : Seed.Contains g raw) (chg : Changed raw b) (inc : Seed.Contains b h)
    (c : Cell) (m : c ∈ cs) (i j : ℕ) :
    Detail d h side ⟨c.addr,cache b c,c.point,i,j⟩ := by
  obtain ⟨a,n,l,q⟩ := rep.rows c m
  obtain ⟨v,rd,fields,_⟩ := chg.2 _ _ (sub _ _ l)
  obtain ⟨w,lk,wf,_⟩ := chg.2 _ _ (sub _ _ q)
  have ptr : v 2 = .ptr a := by rw [fields 2 (by decide) (by decide)];simp [locatorRow]
  have addr : cache b c = a := by simp [cache,rd,ptr]
  rw [addr]
  have eq (f : Fin 10) (f5 : f ≠ 5) (f6 : f ≠ 6) (lo : 3 ≤ f.val) : v f = .nil := by
    rw [fields f f5 f6]
    simp [locatorRow,show f ≠ 0 by omega,show f ≠ 1 by omega,show f ≠ 2 by omega]
  have rs : resetRow v (save w v) = v := by
    funext f
    fin_cases f <;> first | rfl | exact (eq _ (by decide) (by decide) (by decide)).symm
  have r3 : w 3 = .nil := by rw [wf 3 (by decide) (by decide)];rfl
  have r4 : w 4 = .nil := by rw [wf 4 (by decide) (by decide)];rfl
  have rc : resetCache (save w v) = w := by
    funext f
    fin_cases f <;> first | rfl | exact r3.symm | exact r4.symm
  refine ⟨⟨v,w,inc _ _ rd,inc _ _ lk,ptr,rs,rc,?_,?_,?_,?_⟩,
    (at_read (inc _ _ rd) _).trans ptr,⟨w,inc _ _ lk,?_,?_,?_⟩,?_⟩
  · exact eq _ (by decide) (by decide) (by decide)
  · exact eq _ (by decide) (by decide) (by decide)
  · exact eq _ (by decide) (by decide) (by decide)
  · exact eq _ (by decide) (by decide) (by decide)
  · rw [wf 0 (by decide) (by decide)];rfl
  · rw [wf 1 (by decide) (by decide)];rfl
  · rw [wf 2 (by decide) (by decide)];rfl
  intro r hit
  obtain rfl := Option.some.inj ((inc _ _ rd).symm.trans hit)
  rw [fields 0 (by decide) (by decide),rep.based c m];rfl

structure Aligned (d : Directory) (h : Rows 10) (side : Bool) (cs : List Cell)
    (k : Cell → ℕ) (xs : List Site) : Prop where
  points : xs.map Site.point = cs.map Cell.point
  start : front xs = head cs
  path : Path h xs
  cells : addresses xs = ids k cs
  detail : ∀ a ∈ xs, Detail d h side a
  named : ∀ c ∈ cs, ∃ a ∈ xs, a.addr = c.addr ∧ a.point = c.point

theorem align (th : Thread b k cs) (inc : Seed.Contains b h)
    (good : ∀ c ∈ cs, ∀ i j, Detail d h side ⟨c.addr,k c,c.point,i,j⟩)
    (n : nodes.length = cs.length) (l : leaves.length = cs.length) :
    ∃ xs, Aligned d h side cs k xs ∧ xs.map Site.node = nodes ∧ xs.map Site.leaf = leaves := by
  induction cs generalizing nodes leaves with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at n l
    exact ⟨[],⟨rfl,rfl,trivial,rfl,by simp,by simp⟩,n.symm,l.symm⟩
  | cons c cs ih =>
    cases nodes with
    | nil => simp at n
    | cons i nodes =>
      cases leaves with
      | nil => simp at l
      | cons j leaves =>
        obtain ⟨⟨r,lk,edge,_⟩,_,tl⟩ := th
        obtain ⟨xs,a,e,f⟩ := ih tl (fun _ m => good _ (.tail _ m))
          (nodes:=nodes) (leaves:=leaves) (by simpa using n) (by simpa using l)
        let x : Site := ⟨c.addr,k c,c.point,i,j⟩
        refine ⟨x::xs,⟨by rw [List.map_cons,List.map_cons,a.points],rfl,
          ⟨(at_read (inc _ _ lk) _).trans (edge.trans a.start.symm),a.path⟩,?_,?_,?_⟩,
          by rw [List.map_cons,e],by rw [List.map_cons,f]⟩
        · exact congrArg (fun zs => c.addr :: k c :: zs) a.cells
        · intro y m
          rcases List.mem_cons.mp m with rfl|m
          · exact good c (.head _) i j
          exact a.detail _ m
        intro y m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨x,.head _,rfl,rfl⟩
        obtain ⟨z,mz,p⟩ := a.named _ m
        exact ⟨z,.tail _ mz,p⟩

end Start

end DCH.Unified.Merger.DirectLinks
