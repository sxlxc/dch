module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact OracleArray
variable {a b u : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)} {k : ℕ}
  {row : TieBookWrapper.Row} {dir : Bool}

theorem Walked.read (walk : Walked s u l p τ sl k) (off : i ∉ l.site.storage)
    (ne : i ≠ l.site.addr) (rd : s.heap.lookup i = some row) : u.heap.lookup i = some row := by
  obtain ⟨_,part,trim⟩ := walk.trimmed
  have eq : p.site.addr = l.site.addr := by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := trim.update
    rfl
  rw [part.eq,Finmap.lookup_union_right off] at rd
  apply (swapSplit trim.frame).read
  rw [Finmap.lookup_insert_of_ne _ (show i ≠ p.site.addr by rwa [eq])]
  exact rd

theorem Walked.savedHead (walk : Walked (aimCut s a b dir) u l p τ sl k) (pos : s.reg (port 0) = .ptr l.site.addr) :
    saved u (arg 5) = saved s (arg 5) ∧ saved u anchor = .ptr l.site.addr := by
  obtain ⟨_,_,tr⟩ := walk.trimmed
  rw [tr.bank]
  simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,Phase.ready,aimCut,
    Store.put,Function.update_of_ne,Function.update_self,Function.update_of_ne (apart _ _).symm,pos,and_self]

theorem Deleted.pointers (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) :
    saved u (arg 5) = .ptr p.site.addr ∧ saved u anchor = .ptr d.site.addr := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨v,_,_,first,second⟩ := cut.both
  have pos : (stashHead (reload t b)).reg (port 0) = .ptr l.site.addr := by
    simp only [stashHead,Store.put,Function.update_of_ne (apart (arg 5) 0).symm];exact br.head
  have one := (first.savedHead pos).1
  obtain ⟨_,_,tr⟩ := first.trimmed
  have right : saved v (arg 8) = .ptr r.site.addr := by
    have link := br.link
    rw [field,br.left.site] at link
    rw [tr.bank]
    simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,Phase.ready,Store.put,
      Function.update_of_ne,Function.update_self]
    exact link
  obtain ⟨keep,hd⟩ := second.savedHead (by simp [advanceChild,Store.put,right])
  obtain ⟨_,_,td⟩ := second.trimmed
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := tr.update
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := td.update
  refine ⟨keep.trans ?_,hd⟩
  have same : saved (advanceChild v) = saved v := by
    funext i;simp [advanceChild,Fusion.reg_saved,Store.put,apart]
  rw [same,one]
  simp only [Fusion.reg_saved,stashHead,Store.put,Function.update_self]
  exact br.head

def faces (l r : ColumnRay.Shot) :=
  [(l.bound true).addr,l.line.addr,(r.bound false).addr,r.line.addr]

theorem Deleted.read (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    :
    ∀ k ∈ faces l r, ∀ row, b.heap.lookup k = some row → u.heap.lookup k = some row := by
  obtain ⟨⟨o,part,keys⟩,nd,_⟩ := layout
  obtain ⟨_,_,_,br,_,_,_,_,_,hdr,sp⟩ := fork
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append] at old
  have fresh := br.allocation.region (old.parent hdr sp).1
  have uniq := (List.nodup_append.mp fresh.unique).1
  rw [freshRows,List.append_assoc (l.cells true ++ r.cells false)] at uniq
  obtain ⟨dist,_,sep⟩ := List.nodup_append.mp uniq
  obtain ⟨_,_,_,first,second⟩ := cut.both
  intro k m row rd
  have mem : k ∈ l.cells true ++ r.cells false := by simp [Shot.cells,faces] at m ⊢;tauto
  have off : k ∉ l.site.storage.keys.toList ++ r.site.storage.keys.toList :=
    fun bad => sep _ mem _ bad rfl
  simp only [List.mem_append,Finset.mem_toList,Finmap.mem_keys,not_or] at off
  have ne : k ≠ l.site.addr ∧ k ≠ r.site.addr := by
    simp [Shot.cells,List.nodup_cons,faces] at dist m
    grind
  exact second.read off.2 ne.2 (first.read off.1 ne.1 rd)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
