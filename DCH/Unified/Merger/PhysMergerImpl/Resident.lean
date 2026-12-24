module

public import DCH.Unified.Merger.PhysMergerImpl.Views
public import DCH.Unified.Merger.PhysMergerImpl.Focus
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical


/-- A source operation reads only the index and the first field of the
directory. It can run with a replacement search chain in its frame. -/
structure Resident (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (h : Rows 10) : Prop where
  parts : ∃ index x row, IndexRep d index I loc phi x ∧ Seed.Contains x h ∧
    h.lookup dir = some row ∧ row 0 = .ptr index
  away : ∀ q ∈ I.points, d.base q ∉ h.keys
  wired : Wire.Wired h dir I loc

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {h : Rows 10}

theorem PhysRep.resident (rep : PhysRep d dir I loc phi h) : Resident d dir I loc phi h := by
  refine ⟨?_,rep.away,rep.wired⟩
  obtain ⟨i,x,l,r,xs,ys,idx,_,_,dr,dl,n,rfl⟩ := rep.parts
  refine ⟨i,x,_,idx,?_,Finmap.lookup_insert _,by simp [header,directoryRow]⟩
  intro a v lk
  have rd := under dr (under dl lk)
  exact (Finmap.lookup_insert_of_ne _ (fun (e : a = dir) =>
    n (e ▸ Finmap.mem_iff.mpr ⟨_,rd⟩))).trans rd

namespace Resident
variable (rep : Resident d dir I loc phi h)
include rep

theorem legal : I.Legal := by
  obtain ⟨_,_,_,idx,_⟩ := rep.parts
  exact idx.legal

theorem valid_loc : loc.Valid I := by
  obtain ⟨_,_,_,idx,_⟩ := rep.parts
  exact idx.valid_loc

theorem base_disjoint :
    (∀ q ∈ I.points, d.base q ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,_,idx,_⟩ := rep.parts
  exact ⟨rep.away,idx.base_disjoint.2⟩

theorem locator_base (q : Point) (m : q ∈ I.visible) :
    ∃ r, h.lookup (loc.locate q) = some r ∧ r 0 = .ptr (d.base q) := by
  obtain ⟨_,_,_,idx,inc,_⟩ := rep.parts
  obtain ⟨v,lk,b⟩ := idx.locator_base q m
  exact ⟨v,inc _ _ lk,b⟩

theorem rep_congr_dir (same : ∀ q ∈ I.points, d'.base q = d.base q) :
    Resident d' dir I loc phi h := by
  obtain ⟨i,x,r,idx,rest⟩ := rep.parts
  exact ⟨⟨i,x,r,idx.rep_congr_dir same,rest⟩,fun q m => same q m ▸ rep.away q m,rep.wired⟩

theorem core : ∃ root owned, CoreRep d root I loc owned ∧ Seed.Contains owned h := by
  obtain ⟨_,_,_,idx,sub,_⟩ := rep.parts
  obtain ⟨_,_,_,_,_,bands,f,_⟩ := idx.parts
  obtain ⟨_,_,_,_,_,base,inc⟩ := bands.core
  exact ⟨_,_,base,fun _ _ lk => sub _ _ (f.contains _ _ (inc _ _ lk))⟩

theorem visible : Copy.Source h (.report 5) (I.visible.map (Report.shell d loc)) := by
  obtain ⟨_,_,base,inc⟩ := rep.core
  obtain ⟨A,B,out,_,_,load,_,sub,vis,rfl,_,_,src⟩ := base.graph
  have eq : I.visible.map (Report.shell d (table out)) = out := by
    rw [← vis,List.map_map]
    refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id _)
    intro c m
    change Cell.mk ((table out).locate c.point) (d.base c.point) c.point = c
    rw [← table_named vis c m,← load.info.2.2.2.2.1 c (sub m)]
  rw [eq]
  apply reportSource_mono src
  intro c m
  obtain ⟨v,lk,_⟩ := MergerBands.Update.read_report src c m
  exact (inc _ _ lk).trans lk.symm

end Resident

end DCH.Unified.Merger.PhysMergerImpl
