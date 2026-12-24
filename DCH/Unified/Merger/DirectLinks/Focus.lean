module

public import DCH.Unified.Merger.DirectLinks.Slot
public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit (source)
open PointerBridgeSearch
open MergerReplace.Search (atAddr model)
open Splice

variable {d : Directory} {dir : ℕ} {I : Inputs} {loc : LocatorTable} {side : Bool}
  {h g raw : Rows 10} {root : ℕ} {xs ys : List Site} {a : Site}

theorem separate (inc : Seed.Contains g h) :
    ∃ rest, h = g ∪ rest ∧ g.Disjoint rest := by
  let rest := Arena.clearedRows h g.keys.toList
  refine ⟨rest,?_,?_⟩
  · apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ g
    · obtain ⟨r,k⟩ := Finmap.mem_iff.mp m
      rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some k),k,inc _ _ k]
    rw [Finmap.lookup_union_right m]
    simp [rest,Arena.clearedRows_lookup,Finmap.mem_keys,m]
  intro i m n
  rw [← Finmap.mem_keys,show rest = Arena.clearedRows h _ from rfl,Arena.clearedRows_keys] at n
  exact (Finset.mem_sdiff.mp n).2 (by simpa [Finmap.mem_keys] using m)

theorem bypass_shape {ps : List TaggedPoint} {ids : List ℕ}
    (b : Bypass.Paired g ps ids) (wide : 2 ≤ ps.length) {i : ℕ} (mem : i ∈ g) :
    ∃ r x, g.lookup i = some r ∧ r 0 = .scalar x ∧ (r 3 ≠ .nil ∨ r 4 ≠ .nil) := by
  rw [← Finmap.mem_keys,b.keys,List.mem_toFinset] at mem
  obtain ⟨j,lt,eq⟩ := List.getElem_of_mem mem
  obtain ⟨k,store⟩ := b.stored
  have bound : j < ps.length := b.len ▸ lt
  have rd := store.nodeRow j bound
  have addr : atAddr ids j = i := by simp [atAddr,lt,eq]
  rw [addr] at rd
  refine ⟨_,_,rd,rfl,?_⟩
  by_cases e : j = 0
  · right; simp [ptrRow,model,e,show 1 ≠ ps.length by omega]
  left; simp [ptrRow,e]

def Keeps (h g : Rows 10) (root : ℕ) (xs ys : List Site) :=
  ∀ i, i = root ∨ i ∈ addresses (xs ++ ys) → g.lookup i = h.lookup i

theorem View.focus (v : View d dir I loc side h root xs ys)
    (o : Overlay raw h (xs ++ ys)) (lane : Lane raw I side xs) :
    ∃ chain rest i j k l, h = chain ∪ rest ∧ chain.Disjoint rest ∧
      Bypass.Paired chain (source I side) (i :: j :: xs.map Site.node ++ [k,l]) ∧
      Keeps h rest root xs ys := by
  obtain ⟨chain,i,j,k,l,inc,pair⟩ := lane.search
  have wide : 2 ≤ (source I side).length := by
    cases side <;> simp [source,PerturbBridge.west,PerturbBridge.east,PerturbBridge.wrap]
  have apart (z) (m : z ∈ chain) : z ∉ addresses (xs ++ ys) := by
    obtain ⟨u,x,lk,scalar,nonempty⟩ := bypass_shape pair wide m
    have rd := inc _ _ lk
    intro hit
    obtain ⟨c,mc,e⟩ := List.mem_flatMap.mp hit
    obtain ⟨r,t,lr,lv,_,y,w⟩ := o.back c mc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e | e
    · obtain ⟨r',_,l',ptr,_⟩ := v.rows c mc
      rw [e,y] at rd
      obtain rfl := Option.some.inj (l'.symm.trans lr)
      rw [← Option.some.inj rd] at scalar
      change r' 0 = _ at scalar
      rw [ptr] at scalar;contradiction
    rw [e,w] at rd
    rw [← Option.some.inj rd] at nonempty
    exact nonempty.elim (fun ne => ne rfl) (fun ne => ne rfl)
  have sub : Seed.Contains chain h := fun z r lk =>
    (o.outside z (apart z (Finmap.mem_of_lookup_eq_some lk))).trans (inc z r lk)
  obtain ⟨rest,eq,sep⟩ := separate sub
  refine ⟨chain,rest,i,j,k,l,eq,sep,pair,?_⟩
  intro z hit
  have miss : z ∉ chain := by
    intro present
    rcases hit with e | hit
    · subst z
      obtain ⟨r,x,lk,scalar,_⟩ := bypass_shape pair wide present
      obtain ⟨t,rd,left,right⟩ := v.rootRow
      obtain rfl := Option.some.inj ((sub _ _ lk).symm.trans rd)
      cases side <;> cases xs <;> cases ys <;>
        simp [Seed.field,front,scalar] at left right
    exact apart _ present hit
  rw [eq,Finmap.lookup_union_right miss]

end DCH.Unified.Merger.DirectLinks
