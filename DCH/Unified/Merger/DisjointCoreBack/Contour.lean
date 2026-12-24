module
public import DCH.Unified.Merger.DisjointCoreBack.Protected
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreFront DisjointCoreCreate
namespace Hull

/-- The ordered decomposition into lane edges and crossing edges, without heap reads. -/
inductive Contour (x y : Data) : ℕ → List Job → ℕ → List Edge → Prop
  | stop {a} (m : a ∈ y.all.map Loc.addr) : Contour x y a [] a []
  | along {a b c zs es} (step : ∃ d i, ((y.lane d).map Loc.addr)[i]? = some a ∧
      ((y.lane d).map Loc.addr)[i+1]? = some b)
      (tail : Contour x y b zs c es) : Contour x y a zs c ((a,b)::es)
  | cross {c zs es} {z : Job} (l : Contact x z.l) (r : Contact x z.r)
      (k : z.l.addr ∈ y.all.map Loc.addr)
      (tail : Contour x y z.r.addr zs c es) :
      Contour x y z.l.addr (z::zs) c ((z.l.addr,z.r.addr)::es)

variable {x y : Data} {a b c : ℕ} {es : List Edge} {zs : List Job} {h : Heap}
  {w : Window} {v : TieBookWrapper.Data} {ps : List Point}

theorem point (s : Skeleton y w v ps h) (n : ∀ d, DisjointCoreFront.nodes y d = DisjointCoreFront.nodes x d)
    (m : a ∈ y.all.map Loc.addr) : PointAt x h a := by
  have sub : a ∈ y.bodyIds := addresses (x:=y) (out:=y.all) (List.Subset.refl _) m
  have key := List.mem_toFinset.mpr sub
  rw [← s.inv.keys,Finmap.keys_erase,Finset.mem_erase] at key
  refine ⟨key.2,?_⟩
  intro d hit
  rw [← n] at hit
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp hit
  have nd := s.inv.simple
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  exact nd.1.1.2.2 _ (List.mem_append_left _ m) _ (List.mem_map_of_mem (inAll k)) rfl

theorem laneRead (s : Skeleton y w v ps h) (n : ∀ d, DisjointCoreFront.nodes y d = DisjointCoreFront.nodes x d)
    (step : ∃ d i, ((y.lane d).map Loc.addr)[i]? = some a ∧
      ((y.lane d).map Loc.addr)[i+1]? = some b) :
    PointAt x h a ∧ Field h a 1 (.ptr b) := by
  obtain ⟨d,i,l,r⟩ := step
  rw [List.getElem?_map,Option.map_eq_some_iff] at l
  obtain ⟨u,lk,rfl⟩ := l
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp lk
  obtain ⟨_,_,_,_,_,_,row⟩ := s.cells d i hi
  have read := row.saved 1 (by intro k;contradiction) (by intro k;contradiction)
  change Field _ _ _ (DisjointCore.next _ _) at read
  rw [DisjointCore.next,r] at read
  exact ⟨point s n (List.mem_map_of_mem (inAll (List.getElem_mem hi))),read⟩

theorem Route.along (tail : Route x h b zs c es) (live : PointAt x h a)
    (rd : Field h a 1 (.ptr b)) (off : a ∉ es.map Prod.fst ++ [c]) :
    Route x h a zs c ((a,b)::es) := by
  obtain ⟨e,ls,rs,first_,last,rfl⟩ := tail
  cases first_ with
  | nil =>
    exact ⟨a,[],_,.nil live,.next live.2 (fun eq => off (by simp [eq])) rd last,rfl⟩
  | @cons _ _ z zs l r path left right rest =>
    have ne : a ≠ z.l.addr := by
      intro eq
      apply off
      simp [eq]
    exact ⟨_,_,_,.cons (.next live.2 ne rd path) left right rest,last,rfl⟩

theorem Contour.route (s : Skeleton y w v ps h) (n : ∀ d, DisjointCoreFront.nodes y d = DisjointCoreFront.nodes x d)
    (p : Contour x y a zs c es) (nd : (es.map Prod.fst ++ [c]).Nodup) :
    Route x h a zs c es := by
  induction p with
  | stop m => exact ⟨_,[],[],.nil (point s n m),.stop (point s n m),rfl⟩
  | along step _ ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨live,read⟩ := laneRead s n step
    exact (ih tail).along live read off
  | cross l r k _ ih =>
    obtain ⟨_,_,_,first_,last,rfl⟩ := ih (List.nodup_cons.mp nd).2
    exact ⟨_,_,_,.cons (.stop (point s n k)) l r first_,last,rfl⟩

end Hull

end DCH.Unified.Merger.DisjointCoreBack
