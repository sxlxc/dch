module

public import DCH.Unified.Merger.MergerReplace.Full
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Report
open DCH.Merger.Physical

def shell (d : Directory) (loc : LocatorTable) (p : Point) : Cell :=
  ⟨loc.locate p,d.base p,p⟩

variable {d : Directory} {dir phi : ℕ} {J I : Inputs} {loc : LocatorTable}
    {h : Rows 10} {p : Point} {side : Bool} {L : List Point}

theorem visible (rep : MergerRep d dir J loc phi h) :
    Copy.Source h (.report 5) (J.visible.map (shell d loc)) := by
  obtain ⟨root,x,l,r,_,_,idx,_,_,dr,dl,n,rfl⟩ := rep.parts
  obtain ⟨_,_,_,_,_,a,f,_⟩ := idx.parts
  obtain ⟨_,_,_,_,_,core,inc⟩ := a.core
  obtain ⟨A,B,out,_,_,load,_,sub,vis,rfl,_,_,src⟩ := core.graph
  have eq : J.visible.map (shell d (table out)) = out := by
    rw [← vis,List.map_map]
    refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id _)
    intro c m
    change Cell.mk ((table out).locate c.point) (d.base c.point) c.point = c
    rw [← table_named vis c m,← load.info.2.2.2.2.1 c (sub m)]
  rw [eq]
  apply reportSource_mono src
  intro c m
  obtain ⟨v,lk,_⟩ := MergerBands.Update.read_report src c m
  have more := under dr (under dl (f.contains _ _ (inc _ _ lk)))
  have ne : c.addr ≠ dir := fun e => n (e ▸ Finmap.mem_iff.mpr ⟨_,more⟩)
  rw [Finmap.lookup_insert_of_ne _ ne,more,lk]

theorem contiguous (edit : LegalReplace I side p L) :
    let K := I.replace side p L
    ∃ pre post, K.visible = pre ++ I.report K ++ post := by
  intro K
  by_cases m : p ∈ K.points
  · exact ⟨[],K.visible,by rw [(edit.retained_coordinate m).2.2];rfl⟩
  obtain ⟨pre,post,cut⟩ := List.append_of_mem edit.exposed
  exact ⟨pre,post,DCH.JoinDelete.chain_splice m edit.union_shrinks
    (fun _ hx ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp hx)) ne) cut⟩

private theorem suffix {a b : List Cell} (src : Copy.Source h (.report 5) (a++b)) :
    Copy.Source h (.report 5) b := by
  induction a with
  | nil => exact src
  | cons _ _ ih => exact ih src.2.2

def cut (v : Row) := Function.update v 5 Word.nil

private theorem isolate {xs ys : List Cell} {last : Cell}
    (src : Copy.Source h (.report 5) (xs ++ last::ys))
    (fresh : last.addr ∉ xs.map Cell.addr) :
    ∃ v, h.lookup last.addr = some v ∧
      Copy.Source (h.insert last.addr (cut v)) (.report 5) (xs ++ [last]) := by
  induction xs with
  | nil =>
    obtain ⟨⟨r,l,b,_⟩,_⟩ := src
    exact ⟨r,l,⟨_,Finmap.lookup_insert _,by simp [cut,b],by simp [Copy.link,cut,head]⟩,
      trivial,trivial⟩
  | cons c cs ih =>
    obtain ⟨⟨r,l,b,z⟩,_,tail⟩ := src
    rw [List.map_cons,List.mem_cons,not_or] at fresh
    obtain ⟨v,lk,a⟩ := ih tail fresh.2
    exact ⟨v,lk,⟨r,(Finmap.lookup_insert_of_ne _ (Ne.symm fresh.1)).trans l,b,by
      cases cs <;> exact z⟩,trivial,a⟩

theorem slice (edit : LegalReplace I side p L)
    (rep : MergerRep d dir (I.replace side p L) loc phi h)
    {xs : List Point} {last : Point}
    (eq : I.report (I.replace side p L) = xs ++ [last]) :
    ∃ v, h.lookup (loc.locate last) = some v ∧
      Copy.Source (h.insert (loc.locate last) (cut v)) (.report 5)
        ((xs ++ [last]).map (shell d loc)) := by
  obtain ⟨pre,post,order⟩ := contiguous edit
  rw [eq] at order
  have src := visible rep
  rw [order,List.map_append,List.map_append,List.map_append,List.append_assoc,
    List.append_assoc,List.map_singleton,List.singleton_append] at src
  rw [List.map_append,List.map_singleton]
  apply isolate (suffix src)
  rw [List.map_map]
  intro m
  obtain ⟨x,mx,same⟩ := List.mem_map.mp m
  have nd := Tie.Book.nodup (I.replace side p L)
  rw [order] at nd
  have sep := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  have a := rep.valid_loc x (by simp [order,mx])
  change loc.locate x = loc.locate last at same
  rw [same,rep.valid_loc last (by simp [order])] at a
  have e := (Option.some.inj a).symm
  exact (List.nodup_append.mp sep).2.2 x mx last List.mem_cons_self e

end Report

end DCH.Unified.Merger.MergerReplace
