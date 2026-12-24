module
public import DCH.Unified.Merger.DisjointCoreWindow.TaggedFlip
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane
open DisjointCoreCreate.IndexLane IncidentLane
open TieBookWrapper (Mem)

def packed (vs : List Loc) (ads : List ℕ) :=
  List.zipWith (fun v i => {v with node := i}) vs ads

variable {vs : List Loc} {ads : List ℕ} {s : Mem} {f h g k : Heap} {p : Word}
  {ys : List (Loc × IncidentRec)} {v : Loc} {u : IncidentRec} {i : ℕ} {row : Row}

theorem packed_maps (len : ads.length = vs.length) :
    (packed vs ads).map Loc.addr = vs.map Loc.addr ∧ (packed vs ads).map Loc.node = ads ∧
    (packed vs ads).map Loc.point = vs.map Loc.point := by
  induction vs generalizing ads with
  | nil => cases ads <;> simp_all [packed]
  | cons v vs ih =>
    cases ads with
    | nil => simp at len
    | cons i ads =>
      obtain ⟨a,b,c⟩ := ih (Nat.succ.inj len)
      simp only [packed,List.zipWith_cons_cons,List.map_cons] at *
      exact ⟨congrArg _ a,congrArg _ b,congrArg _ c⟩

theorem packed_mem (m : v ∈ packed vs ads) : ∃ u ∈ vs, ∃ i ∈ ads, v = {u with node := i} := by
  induction vs generalizing ads with
  | nil => simp [packed] at m
  | cons u us ih =>
    cases ads with
    | nil => simp [packed] at m
    | cons i ads =>
      rcases List.mem_cons.mp m with rfl|tail
      · exact ⟨_,List.mem_cons_self,_,List.mem_cons_self,rfl⟩
      obtain ⟨z,mz,j,mj,eq⟩ := ih tail
      exact ⟨z,.tail _ mz,j,.tail _ mj,eq⟩

theorem book_out (bk : Book h g p ys) (m : (v,u) ∈ ys) : u.addr ∉ h := by
  induction bk with
  | nil => contradiction
  | cons prev _ _ fresh ih =>
    rcases List.mem_cons.mp m with eq|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact fun n => fresh (prev.old n)
    exact ih tail

theorem book_same (bk : Book h g p ys) (rd : h.lookup i = some row)
    (off : ∀ z ∈ ys, i ≠ z.1.addr) : g.lookup i = some row := by
  induction bk with
  | nil => exact rd
  | @cons g w r u xs prev _ _ fresh ih =>
    have keep := ih (fun z m => off z (.tail _ m))
    have ne : i ≠ w.addr := off _ List.mem_cons_self
    have diff : i ≠ u.addr := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some keep)
    rw [install,Finmap.lookup_insert_of_ne _ diff,
      Finmap.lookup_insert_of_ne _ ne]
    exact keep

theorem vacant_read (path : Vacant h p vs) (m : v ∈ vs) :
    ∃ r, h.lookup v.addr = some r ∧ r 7 = optPtr v.shortcut := by
  induction vs generalizing p with
  | nil => contradiction
  | cons w ws ih =>
    obtain ⟨⟨_,rd,_,_,_,cut⟩,tail⟩ := path
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨_,rd,cut⟩
    exact ih tail n

theorem unframe (sp : Split g k f) (rd : g.lookup i = some row) (off : i ∉ f) :
    k.lookup i = some row := by
  have mem : i ∈ k := by
    have m := Finmap.mem_of_lookup_eq_some rd
    rw [sp.eq] at m
    exact (Finmap.mem_union.mp m).resolve_right off
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mem
  exact lk.trans ((sp.read lk).symm.trans rd)

theorem packet_tagged (acc : PatchAccess s f vs ads) (bk : Book s.heap g p ys)
    (order : ys.map Prod.fst = vs.reverse) (sp : Split g k f) :
    Tagged k (packed vs ads) (fun _ _ => none) := by
  obtain ⟨loc,nodes,pts⟩ := packed_maps acc.len
  unfold Tagged
  rw [loc,nodes,pts]
  refine ⟨acc.search.toLayout,?_⟩
  intro i hi
  have len : i < ads.length := by
    rw [acc.len,← List.length_map (as:=vs) Loc.point];exact hi
  have m : MergerReplace.Search.atAddr ads i ∈ ads := by
    simp [MergerReplace.Search.atAddr,len]
  obtain ⟨off,ne⟩ := acc.nodeOut _ m
  refine unframe sp (book_same bk (acc.search.nodeRow _ hi) ?_) off
  intro z mz e
  apply ne
  have sub : z.1 ∈ vs := List.mem_reverse.mp (by rw [← order];exact List.mem_map_of_mem mz)
  exact e.symm ▸ List.mem_map_of_mem sub

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
