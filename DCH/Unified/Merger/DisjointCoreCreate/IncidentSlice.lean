module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentWrites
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

theorem walk (path : Mark.path h (vs++q::ys)) (nd : (ids (vs++q::ys)).Nodup) :
    Tour h q.addr (first (vs++q::ys)) vs ∧ Read h q.addr 1 (first ys) := by
  induction vs with
  | nil =>
    obtain ⟨r,lk,n,_⟩ := path.1
    exact ⟨.done,_,lk,n⟩
  | cons v vs ih =>
    obtain ⟨⟨r,lk,n,_⟩,tail⟩ := path
    obtain ⟨fr,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨go,rd⟩ := ih tail nd
    exact ⟨.step ⟨_,lk,n⟩ (fun e => fr (e.symm ▸ List.mem_map_of_mem
      (List.mem_append_right vs (List.mem_cons_self (a:=q) (l:=ys))))) go,rd⟩

theorem endSplit (e : xs.getLast? = some q) : ∃ us, xs = us++[q] := by
  have ne : xs ≠ [] := by rintro rfl;contradiction
  have eq := List.dropLast_append_getLast ne
  have l : xs.getLast ne = q := by simpa [List.getLast?_eq_some_getLast ne] using e
  exact ⟨_,by rw [← l];exact eq.symm⟩

def start (z : SiteData) (w : Word) : Word :=
  if z.owner.isNone ∧ w ≠ .ptr z.lo.vertex.addr then .ptr z.lo.vertex.addr else .ptr z.hi.vertex.addr

def Route (h : Heap) (z : SiteData) :=
  ∃ w, Read h z.hi.vertex.addr 1 w ∧ Tour h z.hi.vertex.addr (start z w) z.inner.dropLast

theorem route (a : Assembled x h) (facts : Log.Facts x b h z) : Route h z := by
  cases own : z.owner with
  | some o =>
    obtain ⟨_,hit⟩ := facts.owner _ own
    have m := facts.high.1
    obtain ⟨d,mem⟩ : ∃ d, z.hi.vertex ∈ x.lane d := by
      rcases List.mem_append.mp m with l|r
      · exact ⟨false,l⟩
      exact ⟨true,r⟩
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨_,_,_,_,_,_,lk⟩ := (a.lanes _).cells i hi
    refine ⟨_,⟨_,by rwa [e] at lk,rfl⟩,?_⟩
    simp [start,own,hit.empty];exact .done
  | none =>
    obtain ⟨l,r,eq,lo,hi⟩ := facts.span own
    have simple : (ids (x.lane b)).Nodup := by
      have nd := (Relabel.apart a).1
      rw [Data.all,List.map_append,List.nodup_append] at nd
      cases b
      · exact nd.1
      exact nd.2.1
    cases e : z.inner with
    | nil =>
      rw [e,List.append_nil] at eq hi
      rw [e,List.nil_append] at lo
      obtain ⟨u,rfl⟩ := endSplit hi
      cases r with
      | nil => contradiction
      | cons v vs =>
        have ev := Option.some.inj lo
        rw [List.append_assoc,List.singleton_append] at eq
        obtain ⟨_,lk,n,_⟩ := (Mark.path_of (Cuts.path_from (a.lanes b) eq)).1
        exact ⟨.ptr v.addr,⟨_,lk,n⟩,by rw [ev];simp [start,e];exact .done⟩
    | cons v vs =>
      rw [e,List.cons_append] at lo
      have ev := Option.some.inj lo
      rw [e,List.getLast?_append_of_ne_nil l (l₂:=v::vs) (by simp)] at hi
      obtain ⟨us,split⟩ := endSplit hi
      rw [e,split,List.append_assoc l,List.append_assoc us,List.singleton_append] at eq
      have path := Mark.path_of (Cuts.path_from (a.lanes b) eq)
      rw [eq,ids,List.map_append,List.nodup_append] at simple
      obtain ⟨go,rd⟩ := walk path simple.2.1
      rw [← List.singleton_append] at go
      refine ⟨_,rd,?_⟩
      have ne : first r ≠ .ptr v.addr := by
        have nd := simple.2.1
        rw [← List.singleton_append,← List.append_assoc,← split,List.cons_append] at nd
        intro bad
        exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr <| by
          cases r with
          | nil => contradiction
          | cons w ws => exact ⟨w,List.mem_append_right _ List.mem_cons_self,Word.ptr.inj bad⟩)
      rw [start,← ev,ite_eq_left ⟨by simp [own],ne⟩]
      rw [← List.append_assoc,← split] at go
      rw [e,split,List.dropLast_concat]
      exact go

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
