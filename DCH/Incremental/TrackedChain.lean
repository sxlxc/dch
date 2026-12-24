module

public import DCH.Incremental.ChainProtection
public import DCH.Machine.ArenaProjection
public import DCH.Machine.ClearRegisters
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! The mutable chain owns a traversable region within an arbitrary
six-field heap. Its geometric searches use only the four data fields. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.TrackedChain
open PointerMachine Protection Arena Columns.TreeMachine NeighborPayload
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev State := Arena.Mem 26 4

structure Index (h : Heap 6) (xs : List ℕ) (ids : Finset ℕ) (read : Word→Nbr) (t : NativeTree) : Prop where
  chain : Chain (project h) ids read t
  managed : Managed h xs
  local_ : active t ids⊆xs.toFinset

theorem Index.empty (h : Heap 6) (read : Word→Nbr) : Index h [] ∅ read .nil :=
  ⟨Chain.empty ..,⟨by simp,by simp,trivial⟩,by simp [NeighborPayload.active,names]⟩

theorem Index.mono {h k : Heap 6} {xs ids read t} (idx : Index h xs ids read t)
    (frame : ∀i∈xs,k.lookup i=h.lookup i) : Index k xs ids read t := by
  have same (i) (hi : i∈active t ids) : (project k).lookup i=(project h).lookup i := by
    simp [frame i (List.mem_toFinset.mp (idx.local_ hi))]
  have cat := idx.chain.catalog.mono (fun i hi => same i (Finset.mem_union_right _ hi))
  have tree := idx.chain.index.stored.mono (fun i hi => same i (Finset.mem_union_left _ hi))
  refine ⟨⟨⟨tree,idx.chain.index.separate,cat.table,idx.chain.index.references,idx.chain.index.disjoint⟩,cat⟩,
    ⟨idx.managed.nodup,?_,idx.managed.thread.mono ?_⟩,idx.local_⟩
  · intro i hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (idx.managed.live hi))
    exact Finmap.mem_of_lookup_eq_some ((frame i (List.mem_toFinset.mp hi)).trans rd)
  · intro i hi;simp [metadata,frame i hi]

def scratch : List (Fin 30) := ((List.finRange 26).filter (fun (i : Fin 26) => decide (3 ≤ i.val))).map (port (R:=26))
def scrub (s : State) := ClearRegisters.clean s scratch

@[simp] theorem scratch_mem (i : Fin 26) : port i∈scratch ↔ (3 ≤ i.val) := by
  simp [scratch,port]
  exact ⟨fun ⟨a,ge,eq⟩ => Fin.castAdd_inj.mp eq ▸ ge,fun ge => ⟨i,ge,rfl⟩⟩

theorem scratch_away (i : Fin 4) : Fin.natAdd 26 i∉scratch := by
  intro h;obtain ⟨j,_,eq⟩ := List.mem_map.mp h;exact port_ne j i eq

def localStore (s : State) : Store 26 4 := ⟨fun r => s.reg (port r),project s.heap⟩
def outside (h : Heap 6) (xs : List ℕ) := h.keys\xs.toFinset

theorem safe_input {s : State} {xs ids read t} (idx : Index s.heap xs ids read t) (p : Point)
    (ptr : s.reg (port 0)=root t) (x : s.reg (port 1)=.scalar p.1) (y : s.reg (port 2)=.scalar p.2) :
    Guard (protectedRows (project s.heap) t ids) (localStore (scrub s)) := by
  apply idx.chain.guard
  intro r
  change Avoid _ (if port r∈scratch then .nil else s.reg (port r))
  by_cases hi : 3≤r.val
  · simp [hi]
  · have low : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases low with rfl | rfl | rfl
    · simp only [scratch_mem,show ¬3≤(0 : Fin 26).val by decide,ite_false,ptr]
      exact root_safe (fun i hi hh => (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_left _ hi))
    · simp [x]
    · simp [y]

theorem Index.view {s : State} {xs ids read t} (idx : Index s.heap xs ids read t)
    (hd : s.reg (head 26)=front xs .nil) (zero : s.reg (null 26)=.nil) :
    View (outside s.heap xs) (localStore (scrub s)) (scrub s) (metadata s.heap) xs := by
  apply Managed.view (s:=scrub s) idx.managed
  · exact (Finset.sdiff_sdiff_eq_self idx.managed.live).symm
  · exact (ite_eq_right (t:=Word.nil) (scratch_away 0)).trans hd
  · exact (ite_eq_right (t:=Word.nil) (scratch_away 3)).trans zero

theorem Index.covers {h xs ids read t} (idx : Index h xs ids read t) :
    outside h xs ⊆ protectedRows (project h) t ids :=
  fun _ hi => Finset.mem_sdiff.mpr ⟨by simpa using (Finset.mem_sdiff.mp hi).1,
    fun mem => (Finset.mem_sdiff.mp hi).2 (idx.local_ mem)⟩

end DCH.Incremental.TrackedChain
