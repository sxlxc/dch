module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentSlice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate
open TieBookWrapper (Split)
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {s t : Mem} {ws : List (ℕ × ℕ)} {p q v : Loc}
  {vs xs ys : List Loc} {i a : ℕ} {w u : Word}

def tag (z : SiteData) := optPtr (z.owner.map OwnerRec.addr)

structure Ready (h : Heap) (z : SiteData) (next_ : Word) : Prop where
  next : Read h z.addr 1 next_
  lo : Read h z.addr 2 (.ptr z.lo.addr)
  hi : Read h z.addr 3 (.ptr z.hi.addr)
  owner : Read h z.addr 5 (tag z)
  left : Read h z.lo.addr 4 (.ptr z.lo.vertex.addr)
  right : Read h z.hi.addr 4 (.ptr z.hi.vertex.addr)
  live : z.lo.vertex.addr ∈ h.keys
  route : Route h z

def Plan (h : Heap) : List SiteData → Prop
  | [] => True
  | z::ss => Ready h z (top ss) ∧ Plan h ss

theorem Ready.move (a : Ready h z w) (e : Same h g) : Ready g z w := by
  obtain ⟨_,read,go⟩ := a.route
  refine ⟨a.next.move e (by decide),a.lo.move e (by decide),a.hi.move e (by decide),
    a.owner.move e (by decide),a.left.move e (by decide),a.right.move e (by decide),?_,
    _,read.move e (by decide),go.move e⟩
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp a.live)
  obtain ⟨_,rd,_⟩ := e _ _ lk
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)

theorem Plan.move (a : Plan h ss) (e : Same h g) : Plan g ss := by
  induction ss with
  | nil => trivial
  | cons z ss ih => exact ⟨a.1.move e,ih a.2⟩

theorem plan {us : List SiteData} (body : Assembled x h) (files : Log.Files x h)
    (eq : x.archive b = us++ss) : Plan h ss := by
  induction ss generalizing us with
  | nil => trivial
  | cons z ss ih =>
    have len : us.length < (x.archive b).length := by simp [eq]
    have at_ : (x.archive b)[us.length] = z := by simp [eq]
    have n : next ((x.archive b).map SiteData.addr) us.length = top ss := by
      simp only [eq,List.map_append,List.map_cons,next,List.getElem?_append_right
        (show (us.map SiteData.addr).length ≤ us.length+1 by simp),List.length_map]
      cases ss <;> simp [top,firstId,optPtr]
    have lk := ((body.resident b).rows us.length len).1
    rw [at_,n] at lk
    have a := files.facts b z (by rw [eq];simp)
    refine ⟨⟨⟨_,lk,rfl⟩,⟨_,lk,rfl⟩,⟨_,lk,rfl⟩,⟨_,lk,rfl⟩,⟨_,a.low.2.1,rfl⟩,
      ⟨_,a.high.2.1,rfl⟩,?_,route body a⟩,ih (us:=us++[z]) (by simp [eq])⟩
    rw [body.cover];exact List.mem_toFinset.mpr (refs a.low.1).1

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
