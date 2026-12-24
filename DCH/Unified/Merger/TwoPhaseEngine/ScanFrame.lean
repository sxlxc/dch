module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanCuts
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

open Contact
structure Installed (h : Heap) (l : ColumnRay.Shot) : Prop where
  tree : OpenHandle h l
  header : h.lookup l.site.addr = some (l.header l.l l.r)
  bare : l.site.addr ∉ l.site.storage

structure Distinct (l r : ColumnRay.Shot) : Prop where
  separate : l.site.storage.Disjoint r.site.storage
  west : l.site.addr ∉ r.site.storage
  east : r.site.addr ∉ l.site.storage
  ne : l.site.addr ≠ r.site.addr

structure PairFrame (h : Heap) (l r : ColumnRay.Shot) : Prop where
  first : Installed h l
  second : Installed h r
  apart : Distinct l r

theorem Fork.installed (fork : Fork s t j w g n i l r)
    (layout : Layout base s (j::js) done bottom) :
    PairFrame (flagged l r t.heap) l r := by
  obtain ⟨⟨o,part,keys⟩,nd,_⟩ := layout
  obtain ⟨_,_,_,br,_,_,_,_,_,hdr,sp⟩ := fork
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append] at old
  have fresh := br.allocation.region (old.parent hdr sp).1
  have uniq := (List.nodup_append.mp fresh.unique).1
  rw [freshRows,List.append_assoc (l.cells true ++ r.cells false)] at uniq
  obtain ⟨dist,_,sep⟩ := List.nodup_append.mp uniq
  have off (k) (m : k ∈ l.cells true ++ r.cells false) :
      k ∉ l.site.storage ∧ k ∉ r.site.storage := by
    have ne : k ∉ l.site.storage.keys.toList ++ r.site.storage.keys.toList :=
      fun bad => sep _ m _ bad rfl
    simpa [Finmap.mem_keys] using ne
  have lk := off l.site.addr (by simp [Shot.cells])
  have rk := off r.site.addr (by simp [Shot.cells])
  have lb := off (l.bound true).addr (by simp [Shot.cells])
  have rb := off (r.bound false).addr (by simp [Shot.cells])
  have left := (List.nodup_cons.mp (List.nodup_append.mp dist).1).1
  have right := (List.nodup_cons.mp (List.nodup_append.mp dist).2.1).1
  have keep (k) (a : k ≠ (l.bound true).addr) (b : k ≠ (r.bound false).addr) :
      (flagged l r t.heap).lookup k = t.heap.lookup k := by
    rw [flagged,Finmap.lookup_insert_of_ne _ b,Finmap.lookup_insert_of_ne _ a]
  obtain ⟨ol,sl,tl⟩ := br.handleL
  obtain ⟨or_,sr,tr⟩ := br.handleR
  have cross (p q) (a : p ∈ l.cells true) (b : q ∈ r.cells false) : p ≠ q :=
    fun eq => br.separate a (eq.symm ▸ b)
  refine ⟨⟨⟨ol,?_,tl⟩,?_,lk.1⟩,⟨⟨or_,?_,tr⟩,?_,rk.2⟩,
    ⟨br.disjoint,lk.2,rk.1,cross _ _ (by simp [Shot.cells]) (by simp [Shot.cells])⟩⟩
  · intro k row rd
    have m := Finmap.mem_of_lookup_eq_some rd
    rw [keep k (fun e => lb.1 (e ▸ m)) (fun e => rb.1 (e ▸ m))]
    exact sl _ _ rd
  · rw [keep _ (fun e => left (by simp [e])) (cross _ _ (by simp [Shot.cells]) (by simp [Shot.cells]))]
    exact br.left.site
  · intro k row rd
    have m := Finmap.mem_of_lookup_eq_some rd
    rw [keep k (fun e => lb.2 (e ▸ m)) (fun e => rb.2 (e ▸ m))]
    exact sr _ _ rd
  rw [keep _ (cross _ _ (by simp [Shot.cells]) (by simp [Shot.cells])).symm (fun e => right (by simp [e]))]
  exact br.right.site

end DCH.Unified.Merger.TwoPhaseEngine.Refine
