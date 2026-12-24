module

public import DCH.Hull.ChartSlotCheck
import Mathlib.Tactic

/-! Transfer a native upper chain through an allocation renaming.
The addresses of all point bases are fixed because an output vertex
was visible in at least one of the two child chains. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Merger.Physical SourceSplice
open scoped Classical

variable {H K : Rows 9} {f : Names} {i : ℕ} {w : Word} {r : Fin 9} {xs : List Cell}
  {d : JoinDelete.Physical.Directory} {S T : Finset Point} {v : Word}

def moved (f : Names) (c : Cell) : Cell := ⟨f c.addr,f c.base,c.point⟩

theorem renamed_read (e : Embeds f ∅ H K) (rd : FingerTree.Code.read H i r=some w) :
    FingerTree.Code.read K (f i) r=some (word f w) := by
  obtain ⟨row,hit,h⟩ := Option.map_eq_some_iff.mp rd
  simp [FingerTree.Code.read,e.localRow _ _ hit,h]

theorem renamed_chain (e : Embeds f ∅ H K) (chain : Merger.Physical.Chain H 1 xs) :
    Merger.Physical.Chain K 1 (xs.map (moved f)) := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨row,rd,base_,hd,⟨u,hit,x,y⟩,rest⟩ := chain
    refine ⟨_,e.localRow _ _ rd,?_,?_,⟨_,e.localRow _ _ hit,?_,?_⟩,ih rest⟩
    · rw [row_apply,base_];rfl
    · rw [row_apply,hd];cases cs <;> rfl
    · rw [row_apply,x];rfl
    · rw [row_apply,y];rfl

theorem renamed_links {ids : List ℕ} (e : Embeds f ∅ H K) (chain : Links H r ids .nil) :
    Links K r (ids.map f) .nil := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    have next := renamed_read e chain.1
    exact ⟨by cases ids <;> exact next,ih chain.2⟩

theorem renamed_thread (e : Embeds f ∅ H K) (th : Thread H i xs) :
    Thread K (f i) (xs.map (moved f)) := by
  have eq : (xs.map (moved f)).map Cell.addr=(xs.map Cell.addr).map f := by
    rw [List.map_map,List.map_map];rfl
  refine ⟨?_,?_,?_,renamed_chain e th.cells⟩
  · rw [eq];exact renamed_links e th.forward
  · rw [eq,←List.map_reverse];exact renamed_links e th.backward
  · rw [eq];exact th.unique.map f.injective

theorem renamed_paths (e : Embeds f ∅ H K) (paths : Paths H i xs) :
    Paths K (f i) (xs.map (moved f)) := by
  have eq (w : Word) : adjusted f w=word f w := by cases w <;> rfl
  have more : Above f H K := by
    refine ⟨fun _ _ rd => renamed_read e rd,?_,?_,?_⟩
    · intro _ _ _ _ _ w rd;rw [eq];exact renamed_read e rd
    · intro _ _ _ w rd;rw [eq];exact renamed_read e rd
    · intro _ _ _ here _ _ back;exact ⟨renamed_read e here,renamed_read e back⟩
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  obtain ⟨n,p⟩ := paths z hz
  exact ⟨n,more.path p⟩

def renamed_root (q : Root d H S w) (e : Embeds f ∅ H K)
    (fixed : ∀p∈UpperChain S,f (d.base p)=d.base p) : Root d K S (word f w) where
  node := f q.node
  cells := q.cells.map (moved f)
  handle := congrArg (word f) q.handle
  thread := renamed_thread e q.thread
  hull := by
    refine ⟨renamed_chain e q.hull.chain,?_,?_⟩
    · rw [List.map_map];exact q.hull.points
    · intro c hc
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
      exact (congrArg f (q.hull.handles z hz)).trans
        (fixed _ (q.hull.points ▸ List.mem_map_of_mem hz))
  count := by rw [List.length_map];exact renamed_read e q.count
  vertical := renamed_paths e q.vertical

theorem old_base (q : Root d H S w) {p} (mem : p∈UpperChain S) : d.base p∈H.keys := by
  rw [←q.hull.points] at mem
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  rw [←q.hull.handles _ hc]
  obtain ⟨_,rd,_,_⟩ := (Chain.hasPayload q.thread.cells hc).2
  exact Finmap.mem_of_lookup_eq_some rd

theorem common (q : Root d H S w) (u : Root d H T v)
    (fixed : ∀i∈H.keys,f i=i) (p : Point) (mem : p∈UpperChain (S∪T)) :
    f (d.base p)=d.base p := by
  apply fixed
  rw [←JoinDelete.inputsAt_visible false] at mem
  have member := upperVertices_subset _ (mem_upperChain.mp mem)
  exact (Finset.mem_union.mp member).elim
    (fun h => old_base q (List.mem_toFinset.mp h))
    (fun h => old_base u (List.mem_toFinset.mp h))

theorem retained (e : Embeds f ∅ K H) {J : Rows 9} (ext : Extends J K)
    (closed : Closed J) (fixed : ∀i∈J.keys,f i=i) : Extends J H := by
  intro i v rd
  have data_ := e.localRow _ _ (ext _ _ rd)
  rw [fixed i (Finmap.mem_of_lookup_eq_some rd)] at data_
  have eq : HeapFrame.row f v=v := by
    funext j
    rw [row_apply];cases hv : v j with
    | nil | scalar _ => rfl
    | ptr a => rw [word,fixed a (closed _ _ rd j _ hv)]
  rw [eq] at data_;exact data_

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
