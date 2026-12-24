module

public import DCH.Merger.TieRedirect
import Mathlib.Tactic

/-! Transfer one linked list of internal handles to one public report. Each step reads one payload, allocates a public locator and an output cell, writes the links and releases the consumed message cell. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical

namespace Book

open Cslib.Algorithms.Lean
variable {w : Book} {name refs next : Point → ℕ} {U V : Set Point} {p q : Point}
  {i j : ℕ} {xs : List Point}

def emit (get : ℕ → TimeM ℕ Point) (w : Book) : List ℕ → TimeM ℕ (Book × List ℕ)
  | [] => do
    TimeM.tick 3
    pure (w,[])
  | h::hs => do
    let q ← get h
    TimeM.tick 18
    let rest ← emit get (w.add q h) hs
    pure (rest.1,w.next::rest.2)

/-- Ghost address function, assigning exactly the addresses returned by the allocator. -/
def extend (start : ℕ) (name : Point → ℕ) : List Point → (Point → ℕ)
  | [] => name
  | p::ps => extend (start+1) (Function.update name p start) ps

theorem untouched (m : p∉xs) (start : ℕ) (name : Point → ℕ) :
    extend start name xs p=name p := by
  induction xs generalizing start name with
  | nil => rfl
  | cons a xs ih =>
    have no := not_or.mp (mt List.mem_cons.mpr m)
    rw [extend,ih no.2,Function.update_of_ne no.1]

variable {get : ℕ → TimeM ℕ Point}

theorem emit_spec (ok : Issued w U name refs) (fresh : ∀q∈xs,q∉U) (nd : xs.Nodup)
    (payload : ∀q∈xs,(get (refs q)).ret=q ∧ (get (refs q)).time=6) :
    let ret := emit get w (xs.map refs)
    let names := extend w.next name xs
    Issued ret.ret.1 (U∪(↑xs.toFinset : Set Point)) names refs ∧
    ret.ret.2=xs.map names ∧ ret.ret.1.next=w.next+xs.length ∧ ret.time=24*xs.length+3 := by
  induction xs generalizing U w name with
  | nil =>
    simp only [List.map_nil,extend,List.toFinset_nil,Finset.coe_empty,Set.union_empty]
    exact ⟨ok,rfl,rfl,rfl⟩
  | cons p xs ih =>
    obtain ⟨no,uniq⟩ := List.nodup_cons.mp nd
    obtain ⟨value,ticks⟩ := payload p List.mem_cons_self
    have clean (q : Point) (h : q∈xs) : q∉insert p U := by
      rw [Set.mem_insert_iff]
      exact not_or.mpr ⟨fun e => no (e ▸ h),fresh q (.tail _ h)⟩
    obtain ⟨reserve,order,extent,bill⟩ := ih (ok.add (fresh p List.mem_cons_self)) clean uniq
      (fun _ h => payload _ (.tail _ h))
    have union : U∪(↑(p::xs).toFinset : Set Point)=insert p U∪(↑xs.toFinset : Set Point) := by
      ext q
      simp only [Set.mem_union,Finset.mem_coe,List.mem_toFinset,List.mem_cons,Set.mem_insert_iff]
      tauto
    have self : extend (w.next+1) (Function.update name p w.next) xs p=w.next := by
      rw [untouched no,Function.update_self]
    simp only [List.map_cons,emit,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,
      TimeM.time_pure,value,ticks,extend,union,order,bill,extent,self,List.length_cons]
    have count : (w.add p (refs p)).next=w.next+1 := rfl
    rw [count]
    exact ⟨reserve,rfl,by omega,by omega⟩

end Book

end DCH.Merger.Tie
