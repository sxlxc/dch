module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexProbe
import Mathlib.Tactic

/-! Execute a selected origin and its possible edge or shortcut hit. The audit preserves exact multiplicities. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

theorem Endpoint.start (a : Endpoint M h z d) :
    ∃ us, Reindex.origin h z d us ∧ Only M us ∧
      Books M h (Reindex.apply h us) (fun _ => []) := by
  by_cases e : (z.endAt d).kind = .established
  · obtain ⟨org,_⟩ := a.ready e
    refine ⟨[⟨_,if d then 4 else 5,z.addr⟩],
      ⟨a.ptr,⟨_,a.bound,rfl⟩,?_⟩,?_,origin_book org.edge d org.live⟩
    · rw [ite_eq_left e]
      exact ⟨⟨_,a.bound,rfl⟩,_,org.ptr,org.live,rfl⟩
    simpa only [Only,List.mem_singleton,forall_eq] using org.active
  exact ⟨[],⟨a.ptr,⟨_,a.bound,rfl⟩,by rw [ite_eq_right e]⟩,by simp [Only],Books.stay M h⟩

theorem Endpoint.face (a : Endpoint M h z d) (cap : capacity M h (writes M z d)) :
    ∃ us, Reindex.Facing h z d us ∧ Only M us ∧
      Books M h (Reindex.apply h us) (writes M z d) := by
  by_cases e : (z.endAt d).kind = .established
  case neg =>
    refine ⟨[],⟨a.ptr,⟨_,a.bound,rfl⟩,by rw [ite_eq_right e]⟩,by simp [Only],?_⟩
    rw [show writes M z d = fun _ => [] by funext i;simp [writes,e]]
    exact Books.stay M h
  obtain ⟨_,l,m,hit⟩ := a.ready e
  have line : (z.endAt d).line = some l := m
  have ptr : Read h (z.endAt d).addr 2 (.ptr l.addr) :=
    ⟨_,a.bound,by simp [boundRow,line,optPtr]⟩
  have action {us} (route : ∀ v, l.hitB = some v → Reindex.Route h l v z.addr us)
      (none : l.hitB = Option.none → us = []) : Reindex.Facing h z d us := by
    refine ⟨a.ptr,⟨_,a.bound,rfl⟩,?_⟩
    rw [ite_eq_left e]
    refine ⟨l,m,ptr,⟨_,hit.cell,rfl⟩,?_⟩
    cases eq : l.hitB with
    | none => exact none eq
    | some v => exact route v eq
  cases eq : l.hitB with
  | none =>
    refine ⟨[],action (by simp [eq]) (fun _ => rfl),by simp [Only],?_⟩
    have none : writes M z d = fun _ => [] := by funext i;simp [writes,e,line,eq]
    rw [none]
    exact Books.stay M h
  | some v =>
    have dest := hit.dest (by simp [eq])
    cases to_ : l.route with
    | none =>
      rw [to_] at dest
      obtain ⟨u,mu,back,_,org⟩ := dest
      have ha : l.hitA = some u := mu
      have cost : writes M z d = fun i => if M.index u = i then [.ptr z.addr] else [] := by
        funext i;simp [writes,e,line,eq,to_,ha]
      rw [cost] at cap
      obtain ⟨us,space,off,book⟩ := space org.active org.live (by
        have h := cap (M.index u)
        simp at h
        omega) z.addr
      rw [fields,ite_eq_right (by simp [org.edge])] at space
      refine ⟨us,action (fun _ b => ⟨b,⟨_,hit.cell,rfl⟩,?_⟩) (by simp [eq]),off,by rwa [cost]⟩
      rw [to_]
      exact ⟨u,mu,⟨_,hit.cell,by simp [lineRow,ha,optPtr]⟩,back,_,org.ptr,space⟩
    | some i =>
      rw [to_] at dest
      obtain ⟨live,active,cut⟩ := dest
      have cost : writes M z d = fun j => if i = j then [.ptr z.addr] else [] := by
        funext j;simp [writes,e,line,eq,to_]
      rw [cost] at cap
      obtain ⟨us,space,off,book⟩ := space active live (by
        have h := cap i
        simp at h
        omega) z.addr
      rw [fields,ite_eq_left cut] at space
      refine ⟨us,action (fun _ b => ⟨b,⟨_,hit.cell,rfl⟩,?_⟩) (by simp [eq]),off,by rwa [cost]⟩
      rw [to_]
      exact space

theorem Endpoint.run (a : Endpoint M h z d) (cap : capacity M h (writes M z d)) :
    ∃ us, Reindex.Writes h z d us ∧ Only M us ∧
      Books M h (Reindex.apply h us) (writes M z d) := by
  obtain ⟨ls,origin,ol,bl⟩ := a.start
  obtain ⟨rs,face,or_,br⟩ := (a.keep (ol.keeps h)).face (bl.more cap)
  refine ⟨_,⟨ls,rs,rfl,origin,face⟩,ol.append or_,?_⟩
  rw [Reindex.apply,List.foldl_append]
  exact bl.seq br

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
