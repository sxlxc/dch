module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderFrame
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open scoped Classical

variable {s : State} {z : SiteData} {p q l r w a b : Word} {xs : List SiteData}
    {d : WindowData} {x : Data} {root : ℕ} {f g : Heap}

theorem live {side : Bool} (h : Direct.Live x f side)
    (keep : Phase.ReadsOn f g (exteriorIds x root d)) : Direct.Live x g side := by
  have lane (v) (m : v ∈ x.lane side) : v ∈ x.all := by cases side <;> simp [Data.all,m]
  have cut (c) (m : c ∈ x.cuts side) (i) (n : i ∈ c.ids) : i ∈ exteriorIds x root d := by
    have mc : c ∈ x.cuts false ++ x.cuts true := by cases side <;> simp [m]
    have key : i ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids := List.mem_flatMap.mpr ⟨c,mc,n⟩
    simp only [exteriorIds,List.mem_cons,List.mem_append,key];tauto
  obtain ⟨u,rows,cells⟩ := h.base
  refine ⟨⟨u,rows,?_⟩,?_,?_,?_,h.owner⟩
  · intro v m row lk
    obtain ⟨t,rd⟩ := cells v m row lk
    have key := List.mem_map_of_mem (f:=Loc.addr) (lane v m)
    exact ⟨t,keep _ (by simp only [exteriorIds,List.mem_cons,List.mem_append,key];tauto) _ rd⟩
  · intro v m
    have key := List.mem_map_of_mem (f:=Loc.cache) (lane v m)
    exact keep _ (by simp only [exteriorIds,List.mem_cons,List.mem_append,key];tauto) _ (h.cache v m)
  · intro c m
    obtain ⟨i,j,lk⟩ := h.cut c m
    exact ⟨i,j,keep _ (cut c m _ (by simp [Cut.ids])) _ lk⟩
  intro c m
  exact ⟨keep _ (cut c m _ (by simp [Cut.ids])) _ (h.definitions c m).1,
    keep _ (cut c m _ (by simp [Cut.ids])) _ (h.definitions c m).2⟩

theorem layout (part : WindowPartition s d x root g (z::xs)) :
    WindowPartition (put s z p q a b w) d x root g (z::xs) := by
  obtain ⟨core,h,sp,dir,keys,nd,lanes,clean⟩ := part.layout
  have mem : z.addr ∈ (z::xs).flatMap SiteData.ids := by simp [Phase.ids_eq]
  have off (i) (m : i ∈ exteriorIds x root d) : i ≠ z.addr :=
    (List.nodup_append.mp nd).2.2 _ m _ mem
  have here : z.addr ∈ h := by rw [← Finmap.mem_keys,keys,List.mem_toFinset]; exact List.mem_append_right _ mem
  have sub : z.addr ∈ core := by rw [dir.eq];exact Finmap.mem_union.mpr (.inr here)
  let row := siteRow z p q a b w
  have keep : Phase.ReadsOn h (h.insert z.addr row) (exteriorIds x root d) :=
    fun i m _ lk => (Finmap.lookup_insert_of_ne _ (off i m)).trans lk
  refine ⟨⟨_,_,sp.insert (sp.sep _ sub) row,swapSplit ((swapSplit dir).insert
    ((swapSplit dir).sep _ here) row),?_,nd,fun side => live (lanes side) keep,?_⟩⟩
  · rw [DCH.Unified.JoinDelete.keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr here),keys]
  intro y m
  apply (clean y m).move
  intro i n
  have key : i ∈ (d.exteriorSites false ++ d.exteriorSites true).flatMap SiteData.ids := List.mem_flatMap.mpr ⟨y,m,n⟩
  exact Finmap.lookup_insert_of_ne _ (off _ (by simp only [exteriorIds,List.mem_cons,List.mem_append,key];tauto))

theorem tail_off (nd : ((z::xs).flatMap SiteData.ids).Nodup) (i) (m : i ∈ xs.flatMap SiteData.ids) :
    i ≠ z.addr := by
  rw [List.flatMap_cons,List.nodup_append] at nd
  exact (nd.2.2 _ (by simp [Phase.ids_eq]) _ m).symm

theorem payload_off (nd : ((z::xs).flatMap SiteData.ids).Nodup) (y) (m : y ∈ z::xs)
    (i) (hi : i ∈ y.lo.addr :: y.hi.addr :: Phase.extras y) : i ≠ z.addr := by
  rcases List.mem_cons.mp m with rfl|m
  · rw [List.flatMap_cons,List.nodup_append,Phase.ids_eq,List.nodup_cons] at nd
    exact fun eq => nd.1.1 (eq ▸ hi)
  exact tail_off nd _ (List.mem_flatMap.mpr ⟨y,m,by rw [Phase.ids_eq];exact .tail _ hi⟩)

end DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderFrame
