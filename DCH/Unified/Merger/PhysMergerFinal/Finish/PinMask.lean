module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPhysical
import Mathlib.Tactic

/-! Certify that every pointer stored in an overlay port targets the surviving heap. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinCourse
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}


open GraphRows ArchivePath
variable {i : ℕ} {j : Fin 10} {row : Row} {tab : IncidentTable} {w : SpineBack.Window}
  {I : Inputs} {G : Finset Point} {ns : List ℕ}

def Local (h : Heap) (q : Word) := q = .nil ∨ ∃ t ∈ h.keys, q = .ptr t

def Pending (x : Data) (h : Heap) (i : ℕ) (j : Fin 10) (q : Word) :=
  q = .nil ∨ ∃ t, (t ∈ h.keys ∨ OwnerPort (schedule x) i j) ∧ q = .ptr t

def Pointer (q : Word) := q = .nil ∨ ∃ i, q = .ptr i

theorem Local.pending {q : Word} (m : Local h q) : Pending x h i j q :=
  m.imp_right fun ⟨t,n,e⟩ => ⟨t,.inl n,e⟩

theorem Pointer.pending {q : Word} (m : Pointer q) (n : OwnerPort (schedule x) i j) :
    Pending x h i j q := m.imp_right fun ⟨t,e⟩ => ⟨t,.inr n,e⟩

theorem local_link (line : Walk h j ns) (m : i ∈ ns) (lk : h.lookup i = some row) :
    Local h (row j) := by
  obtain ⟨pre,rest,rfl⟩ := List.append_of_mem m
  obtain ⟨⟨_,l,e⟩,tail⟩ := Extract.suffix_path line
  cases Option.some.inj (l.symm.trans lk)
  rw [e]
  cases rest with
  | nil => exact .inl rfl
  | cons v vs => exact .inr ⟨_,Finmap.mem_keys.mpr (tail.member List.mem_cons_self),rfl⟩

theorem local_line (line : Extract.line h ns) (m : i ∈ ns) (lk : h.lookup i = some row)
    (hit : j = 7 ∨ j = 8) : Local h (row j) := by
  rcases hit with rfl|rfl
  · exact local_link line.2 (List.mem_reverse.mpr m) lk
  exact local_link line.1 m lk

structure Ports (x : Data) (h : Heap) (w : SpineBack.Window) : Prop where
  plain : ∀ z ∈ x.both, z.owner = none → z.addr ∈ w.left ++ w.right ∨ z.addr ∈ w.fresh
  west : Extract.line h (w.left ++ w.right)
  fresh : Extract.line h w.fresh
  owner : ∀ o ∈ DisjointCoreFront.owners x, ∀ row, h.lookup o.addr = some row →
    Pointer (row 6) ∧ Pointer (row 7)
  cut : CutEndpoints x h
  cache : Pin.Caches x h

theorem Ports.local (a : Ports x h w) (raw : Raw x r tab h)
    (lk : h.lookup i = some row) (m : port x i j) : Pending x h i j (row j) := by
  obtain ⟨p,n,rfl,hit⟩ := m
  have in_heap {i} (n : i ∈ x.bodyIds) : i ∈ h.keys :=
    Finmap.mem_keys.mpr (raw.live (List.mem_cons_of_mem _ n))
  have cache_live {u} (mu : u ∈ x.all) : u.cache ∈ h.keys := by
    have f : u.cache ∈ x.all.map Loc.cache := List.mem_map_of_mem mu
    apply in_heap
    simp only [Data.bodyIds,Data.ids,List.tail_cons,List.mem_append]
    tauto
  suffices ∀ d phase, p ∈ (jobs x d phase).map phase.patch → Pending x h p.addr j (row j) by
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
    rcases n with n|n|n|n|n|n <;> exact this _ _ n
  intro d phase m
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
  cases phase with
  | lane =>
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp me
    obtain ⟨_,l,no|⟨z,mz,q⟩⟩ := a.cache v (inAll mv)
    · cases Option.some.inj (l.symm.trans lk)
      rcases hit with rfl|rfl <;> exact .inl no
    cases Option.some.inj (l.symm.trans lk)
    rcases hit with rfl|rfl <;>
      exact .inr ⟨z.addr,.inl (in_heap (List.mem_append_right _ (Pin.site_mem mz))),q⟩
  | cut =>
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp me
    obtain ⟨u,v,br,_,l,left,right⟩ := a.cut _ c mc
    cases Option.some.inj (l.symm.trans lk)
    rcases hit with rfl|rfl
    · exact .inr ⟨_,.inl (cache_live (inAll br.left)),left⟩
    exact .inr ⟨_,.inl (cache_live (inAll br.right)),right⟩
  | site =>
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
    have own : z ∈ x.both := by cases d <;> simp [Data.both,mz]
    cases e : z.owner with
    | none =>
      rw [siteEntry,e] at lk hit
      rcases a.plain _ own e with m|m
      · exact (local_line a.west m lk hit).pending
      exact (local_line a.fresh m lk hit).pending
    | some o =>
      rw [siteEntry,e] at lk hit n ⊢
      have op := a.owner o (List.mem_filterMap.mpr ⟨_,own,e⟩) _ lk
      rcases hit with rfl|rfl
      · exact op.1.pending ⟨_,n,rfl,rfl,rfl,.inl rfl⟩
      exact op.2.pending ⟨_,n,rfl,rfl,rfl,.inr rfl⟩

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
