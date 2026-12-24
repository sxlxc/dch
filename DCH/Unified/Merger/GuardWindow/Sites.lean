module

public import DCH.Unified.Merger.GuardWindow.Guards
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

open PhysMergerWindow
open DirectLinks (fieldAt DLL)
open Arena (front back Thread)

structure Header where
  addr : ℕ
  leftMarker : ℕ
  rightMarker : ℕ
  polarity : Bool
  splitterHandle : Word
  history : Word
  origin : Point

def Header.cell (x : Header) : Cell := ⟨x.addr,x.leftMarker,x.origin⟩
def sitePrev : Fin 10 := 8
def siteNext : Fin 10 := 9

/-- Markers have two directional incidence slots. Selected origins,
ray exits and equalities may share a site address. -/
structure Payload (h : Rows 10) (xs : List Header) (marks : List (ℕ × Bool × ℕ)) : Prop where
  live : ∀ x ∈ xs, x.addr ∈ h
  fields : ∀ x ∈ xs, fieldAt h x.addr 0 = .ptr x.leftMarker ∧
    fieldAt h x.addr 1 = .ptr x.rightMarker ∧
    fieldAt h x.addr 2 = .scalar (if x.polarity then 1 else 0) ∧
    fieldAt h x.addr 3 = x.splitterHandle ∧ fieldAt h x.addr 4 = x.history
  direct : ∀ m ∈ marks, m.1 ∈ h ∧ m.2.2 ∈ xs.map Header.addr ∧
    fieldAt h m.1 (marker m.2.1) = .ptr m.2.2

structure SiteIndexRep (h : Rows 10) (xs : List Header) (marks : List (ℕ × Bool × ℕ))
    : Prop extends Payload h xs marks where
  unique : (xs.map Header.addr).Nodup
  thread : DLL h sitePrev siteNext .nil (xs.map Header.addr)

variable {h g frame old : Rows 10} {xs ys zs : List Header} {marks : List (ℕ × Bool × ℕ)}

theorem Payload.transport (p : Payload h xs marks) {is : List ℕ} (edit : Hull.Edit h g is) :
    Payload g xs marks := by
  have mem (i) (m : i ∈ h) : i ∈ g := Finmap.mem_keys.mp (edit.keys.symm ▸ Finmap.mem_keys.mpr m)
  refine ⟨fun x m => mem _ (p.live x m),?_,?_⟩
  · intro x m
    rw [edit.low _ 0 (by decide),edit.low _ 1 (by decide),edit.low _ 2 (by decide),
      edit.low _ 3 (by decide),edit.low _ 4 (by decide)]
    exact p.fields x m
  intro m hm
  obtain ⟨live,at_,ptr⟩ := p.direct m hm
  exact ⟨mem _ live,at_,(edit.low _ _ (by unfold marker;split <;> decide)).trans ptr⟩

/-- A detached retirement thread uses field seven, independently of
the stale predecessor and successor links. -/
def spliceSites : CertRefine.Program := .seq 8 (freeSpine 7 0 1 8) Hull.splice

theorem spliceSites_runs {s : Mem} {dead : List ℕ} {l r : Word}
    (heap : s.heap = old ∪ (h ∪ frame)) (sep : old.Disjoint (h ∪ frame))
    (keys : old.keys = dead.toFinset) (nd : dead.Nodup) (spent : Spine 7 old (s.reg 0) dead)
    (dis : h.Disjoint frame) (pre : Thread (Hull.links h) .nil (xs.map Header.addr) l)
    (post : Thread (Hull.links h) r (zs.map Header.addr) .nil)
    (src : Copy.Source h (.report 9) (ys.map Header.cell))
    (prev : s.reg 10 = back (xs.map Header.addr) .nil)
    (cur : s.reg 11 = head (ys.map Header.cell))
    (after : s.reg 12 = front (zs.map Header.addr) .nil)
    (payload : Payload h (xs ++ ys ++ zs) marks)
    (unique : ((xs ++ ys ++ zs).map Header.addr).Nodup)
    (short : dead.length ≤ 24) (small : ys.length ≤ 24) :
    ∃ t g, spliceSites.Runs s t 445 s.size ∧ t.heap = g ∪ frame ∧ g.Disjoint frame ∧
      g.keys = h.keys ∧ SiteIndexRep g (xs ++ ys ++ zs) marks := by
  obtain ⟨u,free,eq,_,nil,keep⟩ := freeSpine_runs 7 0 1 8 (by decide) (by decide)
    (by decide) heap sep keys nd spent
  have order : (xs ++ ys ++ zs).map Header.addr =
      xs.map Header.addr ++ (ys.map Header.cell).map Cell.addr ++ zs.map Header.addr := by
    simp only [List.map_append,List.map_map];rfl
  have live (i) (m : i ∈ (xs ++ ys ++ zs).map Header.addr) : i ∈ h := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact payload.live x hx
  rw [order] at unique live
  obtain ⟨t,g,go,_,_,ht,dg,edit,dll⟩ := Hull.splice_runs eq dis nil
    ((keep 10 (by decide) (by decide) (by decide)).trans prev)
    ((keep 11 (by decide) (by decide) (by decide)).trans cur)
    ((keep 12 (by decide) (by decide) (by decide)).trans after) pre src post unique live
  exact ⟨t,g,(Routine.seq_runs 8 free go).mono (by rw [List.length_map];omega)
    (max_le le_rfl free.output_size),ht,dg,edit.keys,
    payload.transport edit,order.symm ▸ unique,order.symm ▸ dll⟩

end DCH.Unified.Merger.GuardWindow
