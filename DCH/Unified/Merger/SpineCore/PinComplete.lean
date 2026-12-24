module
public import DCH.Unified.Merger.SpineCore.PinBoth
public import DCH.Machine.Call
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}
variable {s y : Machine} {a b head_ : Word}

def factor := 2100 + (rate+2)*520

private theorem estimate (a b s m t n : ℕ) (sub : s ≤ m) (cap : m ≤ 256*n)
    (len : a + b ≤ 8*n) (pos : 1 ≤ n) :
    8*m+10+1+(5+1+(6+((t+2)*(a+s)+5)+1+(6+((t+2)*(b+s)+5)+1+3))) ≤
      (2100 + (t+2)*520)*n := by
  have size : a+s+(b+s) ≤ 520*n := by omega
  have lim := Nat.mul_le_mul_left (t+2) size
  rw [Nat.mul_add,←Nat.mul_assoc] at lim
  rw [Nat.add_mul 2100]
  omega

theorem linear {u : Name} (l : Logical x I ∅ u) (m : Linked x r g h) :
    work x ≤ factor * volume I := by
  have sub := m.unique.length_le_of_subset (List.map_subset SiteData.addr (spine_scan x).sub)
  simp only [List.length_map] at sub
  have cap := l.capacity
  unfold slots at cap
  have n := l.size
  rw [Data.all,List.length_append] at n
  change (spine x).length ≤ x.both.length at sub
  exact estimate _ _ _ _ rate _ sub ((Nat.le_add_right ..).trans cap) n (by unfold volume;omega)

structure Prepared (x : Data) (r : ℕ) (g h k : Heap) : Prop extends Done x r g h k where
  shape : ∀ᶠ t in levels, ∀ A, Certificate t A x →
    Shape t A x (columns t A x) ∧
    (∀ d, Pinned t A x k (columns t A x) d) ∧ Assigned x t (columns t A x) k

theorem complete {n : Name} (live : LiveGraph x r base g tab)
    (l : Logical x I ∅ n) (m : Linked x r g h) (sp : Split s.heap h f)
    (cur : s.reg 9 = .ptr r) :
    ∃ u k, both.Runs s u (factor * volume I) s.size ∧ Split u.heap k f ∧
      Prepared x r g h k ∧ u.reg 0 = s.reg 0 ∧ u.reg 9 = .ptr r ∧ u.reg 21 = ptr (spine x) := by
  have all := l.geometry.and ((Axis.initial l).and (Compare.uniform x))
  obtain ⟨τ,⟨pad,cert,_⟩,fwd,ok⟩ := all.exists
  have sh := fwd _ cert
  obtain ⟨u,k,go,out,done_,_,_,tape,root⟩ :=
    both_runs live m (survey live cert pad ok sh) sh.nonempty sp cur
  refine ⟨_,_,go.mono (linear l m) le_rfl,out,⟨done_,?_⟩,tape,root⟩
  filter_upwards [all] with t facts A proof
  obtain ⟨⟨pa,ca,_⟩,start,uniform⟩ := facts
  obtain rfl := same_input proof ca
  have shape := start _ ca
  obtain ⟨v,j,run,part,res,pins,ok,_⟩ :=
    both_runs live m (survey live ca pa uniform shape) shape.nonempty sp cur
  have eq : u = v := by
    obtain ⟨_,e,a,_⟩ := go.call
    obtain ⟨_,d,b,_⟩ := run.call
    exact e.symm.trans ((congrArg both.memory (a.unique b).1).trans d)
  subst v
  have same (v) (mv : v ∈ x.all) : k.lookup v.cache = j.lookup v.cache := by
    obtain ⟨p,rd,_⟩ := done_.caches v mv
    obtain ⟨q,lk⟩ := Finmap.mem_iff.mp (show v.cache ∈ j by
      rw [←Finmap.mem_keys,res.keys]
      exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (live.placed.cache _ (List.mem_toFinset.mpr mv))))
    exact rd.trans (by rw [Option.some.inj ((out.read rd).symm.trans (part.read lk)),lk])
  refine ⟨shape,Axis.pinned live.graph ca pa shape ?_,ok.move same⟩
  intro v mv active z mz pos side
  obtain ⟨q,lk,target⟩ := pins v mv active z mz pos side
  obtain ⟨p,rd,_⟩ := done_.caches v mv
  obtain rfl := Option.some.inj ((part.read lk).symm.trans (out.read rd))
  exact ⟨_,rd,target⟩

end Pin

end DCH.Unified.Merger.SpineCore.Init
