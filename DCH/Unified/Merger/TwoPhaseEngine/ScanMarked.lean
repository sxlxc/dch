module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanRetain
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
variable {a b u : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)}
  {back : Bool}

structure Marked (h : Heap) (p : ColumnRay.Shot) (back : Bool) : Prop where
  head : h.lookup p.site.addr = some (p.header p.l p.r)
  link : (p.bound back).line = some p.line
  bound : h.lookup (p.bound back).addr = some (invertRow (p.bound back) p.stop)
  edge : ∃ raw, h.lookup p.line.addr = some raw ∧ ∀ i : Fin 10, 5 ≤ i.val → raw i = .nil
  diff : (p.bound back).addr ≠ p.line.addr
  separate : p.site.addr ≠ (p.bound back).addr ∧ p.site.addr ≠ p.line.addr

theorem Marked.mono (m : Marked h p back) (inc : Seed.Contains h g) : Marked g p back := by
  obtain ⟨hd,line,bd,⟨_,lk,t⟩,ne,sep⟩ := m
  exact ⟨inc _ _ hd,line,inc _ _ bd,⟨_,inc _ _ lk,t⟩,ne,sep⟩

theorem raw_line (pr : Present h l back) :
    ∃ raw, h.lookup l.line.addr = some raw ∧ ∀ i : Fin 10, 5 ≤ i.val → raw i = .nil := by
  obtain ⟨row,lk,eq⟩ := pr.line
  refine ⟨_,lk,fun i hi => ?_⟩
  have e := congrFun eq i
  fin_cases i <;> first | exact e | contradiction

theorem Deleted.marked (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : b.heap = flagged l r t.heap) :
    Marked u.heap p true ∧ Marked u.heap d false ∧ (p.cells true).Disjoint (d.cells false) := by
  have rd := cut.read fork layout
  obtain ⟨_,_,_,br,_,_,_,_,_,hdr,sp⟩ := fork
  obtain ⟨⟨o,part,keys⟩,nd,_⟩ := layout
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append] at old
  have fresh := br.allocation.region (old.parent hdr sp).1
  have uniq := (List.nodup_append.mp fresh.unique).1
  simp only [freshRows,Shot.cells,List.cons_append,List.nil_append,List.nodup_cons,
    List.mem_cons,not_or] at uniq
  have ne : (l.bound true).addr ≠ (r.bound false).addr := by tauto
  have ne₁ : (l.bound true).addr ≠ l.line.addr := by tauto
  have ne₂ : (r.bound false).addr ≠ r.line.addr := by tauto
  obtain ⟨row,lk,tail⟩ := raw_line br.left
  obtain ⟨row',lk',tail'⟩ := raw_line br.right
  have one : (l.bound true).line = some l.line ∧ (r.bound false).line = some r.line := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
    exact ⟨rfl,rfl⟩
  obtain ⟨⟨_,hl,_⟩,⟨_,hr,_⟩,_⟩ := cut.installed
  obtain ⟨_,_,_,lt,rt⟩ := cut.both
  obtain ⟨_,_,left⟩ := lt.trimmed
  obtain ⟨_,_,right⟩ := rt.trimmed
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := left.update
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := right.update
  refine ⟨⟨hl,one.1,rd (l.bound true).addr (by simp [faces]) _ ?_,⟨row,rd l.line.addr (by simp [faces]) _ ?_,tail⟩,ne₁,by change l.site.addr ≠ (l.bound true).addr ∧ l.site.addr ≠ l.line.addr;tauto⟩,
    ⟨hr,one.2,rd (r.bound false).addr (by simp [faces]) _ ?_,⟨row',rd r.line.addr (by simp [faces]) _ ?_,tail'⟩,ne₂,by change r.site.addr ≠ (r.bound false).addr ∧ r.site.addr ≠ r.line.addr;tauto⟩,br.separate⟩
  · rw [hp,flagged,Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_insert];rfl
  · have diff : l.line.addr ≠ (r.bound false).addr := by tauto
    rw [hp,flagged,Finmap.lookup_insert_of_ne _ diff,Finmap.lookup_insert_of_ne _ ne₁.symm];exact lk
  · rw [hp,flagged,Finmap.lookup_insert];rfl
  have diff : r.line.addr ≠ (l.bound true).addr := by grind
  rw [hp,flagged,Finmap.lookup_insert_of_ne _ ne₂.symm,Finmap.lookup_insert_of_ne _ diff];exact lk'

end DCH.Unified.Merger.TwoPhaseEngine.Refine
