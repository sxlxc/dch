module
public import DCH.Unified.Merger.DisjointCore.Graph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open SymbolicCreate (HeapSub ShortcutCells)
variable {x : Data} {b : Bool} {h g : Heap}

private theorem cuts_mono {ys ids} (sub : HeapSub h g)
    (r : ShortcutCells h h ys ids) : ShortcutCells g g ys ids := by
  induction ys generalizing ids with
  | nil => cases ids <;> exact r
  | cons y ys ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨a,l,u,rd,lo,hi,n,⟨r₁,x₁,left⟩,⟨r₂,x₂,right⟩⟩,tail⟩ := r
      exact ⟨⟨_,_,_,sub _ _ rd,lo,hi,n,⟨_,sub _ _ x₁,left⟩,⟨_,sub _ _ x₂,right⟩⟩,ih tail⟩

theorem Lane.extend (l : Lane x h b) (sub : HeapSub h g) : Lane x g b := by
  refine ⟨?_,⟨l.tagged.toLayout,fun i hi => sub _ _ (l.tagged.nodeRow i hi)⟩,?_,
    ⟨l.chain.1,cuts_mono sub l.chain.2⟩⟩
  · intro i hi
    obtain ⟨a,k,lk,p,q,e,rd⟩ := l.cells i hi
    exact ⟨a,k,sub _ _ lk,p,q,e,sub _ _ rd⟩
  intro i hi
  obtain ⟨a,k,rd⟩ := l.cut i hi
  exact ⟨sub _ _ a,sub _ _ k,sub _ _ rd⟩

theorem Resident.extend (l : Resident x h b) (sub : HeapSub h g) : Resident x g b := by
  have move (a : BoundRec) (r : a.stored x h) : a.stored x g := by
    refine ⟨r.1,sub _ _ r.2.1,?_⟩
    intro z m
    obtain ⟨i,j,k,rest⟩ := r.2.2 z m
    exact ⟨i,j,sub _ _ k,rest⟩
  refine ⟨?_,l.keyOrder,?_⟩
  · intro i hi
    obtain ⟨r,p,q,cl,os⟩ := l.rows i hi
    refine ⟨sub _ _ r,move _ p,move _ q,cl,?_⟩
    intro o m
    obtain ⟨rd,a⟩ := os o m
    exact ⟨sub _ _ rd,a⟩
  intro s m
  obtain ⟨a,k,r,rd,e⟩ := l.trees s m
  exact ⟨a,k,r,fun i u lk => sub _ _ (rd i u lk),e⟩

def Data.bodyIds (x : Data) := (x.ids 0).tail

/-- The eight disjoint child components, before the directory row exists. -/
structure Assembled (x : Data) (h : Heap) : Prop where
  lanes : ∀ b, Lane x h b
  resident : ∀ b, Resident x h b
  unique : x.bodyIds.Nodup
  cover : h.keys = x.bodyIds.toFinset
  partition : children.owns (headerRow x) h
  hull : x.hull ⊆ x.all
  simple : (x.hull.map Loc.addr).Nodup
  incident : ∀ v ∈ x.all, ∀ i ∈ v.incident, ∃ s ∈ x.both, i = s.addr ∧
    (s.lo.vertex.addr = v.addr ∨ s.hi.vertex.addr = v.addr ∨ v ∈ s.inner)
  shortcut : ∀ v ∈ x.all, ∀ i ∈ v.shortcut, i ∈ (x.cuts v.side).map Cut.addr
  targets : ∀ i r, h.lookup i = some r → ∀ j a, r j = .ptr a →
    a ∈ h.keys ∨ ∃ v ∈ x.all, i = v.addr ∧ j = 0 ∧ v.base = some a
  heads : ∀ j a, headerRow x j = .ptr a → a ∈ h.keys

theorem Assembled.mount (body : Assembled x h) {i : ℕ} (fr : i ∉ h) :
    Graph x i (h.insert i (headerRow x)) := by
  have sub : HeapSub h (h.insert i (headerRow x)) := by
    intro j r lk
    have ne : j ≠ i := fun e => fr (e ▸ Finmap.mem_of_lookup_eq_some lk)
    exact (Finmap.lookup_insert_of_ne _ ne).trans lk
  have ids : x.ids i = i::x.bodyIds := rfl
  refine ⟨Finmap.lookup_insert _,fun b => (body.lanes b).extend sub,
    fun b => (body.resident b).extend sub,?_,?_,?_,body.hull,body.simple,body.incident,
    body.shortcut,?_⟩
  · rw [ids,List.nodup_cons]
    exact ⟨fun m => fr (Finmap.mem_keys.mp (body.cover.symm ▸ List.mem_toFinset.mpr m)),body.unique⟩
  · rw [keys_insert_eq,ids,List.toFinset_cons,body.cover]
  · have sep : h.Disjoint ((∅ : Heap).insert i (headerRow x)) := by
      intro j m n
      rcases Finmap.mem_insert.mp n with rfl|bad
      · exact fr m
      exact Finmap.notMem_empty bad
    have eq : h.insert i (headerRow x) = h ∪ (∅ : Heap).insert i (headerRow x) := by
      rw [rows_union_comm sep,← Finmap.insert_union,Finmap.empty_union]
    rw [eq]
    exact Chain.cons body.partition Chain.nil (Finmap.notMem_empty) sep
  intro j r lk f a ptr
  rw [keys_insert_eq]
  by_cases e : j = i
  · subst j
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    exact .inl (Finset.mem_insert_of_mem (body.heads _ _ ptr))
  rw [Finmap.lookup_insert_of_ne _ e] at lk
  exact (body.targets j r lk f a ptr).imp_left Finset.mem_insert_of_mem

end DCH.Unified.Merger.DisjointCore
