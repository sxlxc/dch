module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Round
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Twins
import Mathlib.Tactic

/-! Locate each operation in its own fresh heap region. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)

variable {bottom : Word}
open Contact OracleArray
variable {a b u v out : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)}
  {other : Heap} {e f : EdgeEquality S T H} {z z' : Crossing.Contact}
  {events : List GuardWindowBridge.Schedule.Event}
variable {xs : List ℕ} {k : ℕ}
open GuardWindowBridge Schedule
variable {item : Event} {dir : Bool}

theorem invertedRows {mid : State} {i₁ i₂ : Event}
    (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) [] bottom)
    (plain : j.z.owner = none) (hp : b.heap = flagged l r t.heap)
    (first : Logged x sd h τ false e a u mid events i₁)
    (second : Logged x sd h τ true f b mid v (i₁::events) i₂)
    (east : Changes (d.cells false) v.heap other) (west : Changes (p.cells true) other y.heap)
    (pl : Patched y.heap p true z τ e) (pr : Patched y.heap d false z' τ f)
    (keep : Seed.Contains base y.heap) (batch : Batch x sd h τ e f a b y out (i₂::i₁::events)) :
    ∃ frame ids job, (ids : List ℕ).length = 5 ∧ Seal τ e f job ∧ job.addr ∈ ids ∧
      saved out (arg 3) = .ptr job.addr ∧ out.heap.lookup job.addr = some (job.raw (saved y (arg 3))) ∧
      (Op.invert job).aux = ids ∧ Op.live x sd frame (.invert job) ∧
      Region frame base (ids ++ eventRows i₂ ++ eventRows i₁) ∧
      Region out.heap frame ((z.finish p.site true :: z'.finish d.site false ::
        js.map Job.z).flatMap SiteData.ids) := by
  have old := cut.region fork layout hp
  rw [List.append_nil,←List.append_assoc] at old
  have live := second.region (first.region (old.perm ((cut.perm fork plain pl pr).append_right _)))
  have keys : y.heap.keys = v.heap.keys := by
    ext
    rw [Finmap.mem_keys,Finmap.mem_keys,west.mem,east.mem]
  have current := live.update keys (by
    intro k m
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp m
    exact (keep _ _ rd).trans (live.keep _ _ rd).symm)
  obtain ⟨q,r,job,g,push,_,one,two⟩ := batch.push
  obtain ⟨k,n,i,j',fk,fn,fi,fj,hi,lo,eq⟩ := push.alloc
  have before := (((current.insert fk (lineRow (reflected r k))).insert fn (boundRow job.hi)).insert fi (lineRow (reflected q i))).insert fj (boundRow job.lo)
  rw [←eq] at before
  let ids := [job.addr,j',i,n,k]
  have all := before.insert push.fresh (job.raw (saved y (arg 3)))
  rw [←push.heap] at all
  change Region _ _ (ids ++ (eventRows i₂ ++ (eventRows i₁ ++ _))) at all
  rw [←List.append_assoc,←List.append_assoc,List.append_assoc _ _ ((js.map Job.z).flatMap _)] at all
  obtain ⟨frame,rest,extra⟩ := all.move.partition
  obtain ⟨key,both⟩ := housed push one two fn fi fj hi lo eq
  refine ⟨frame,ids,job,rfl,.of_push push one two,List.mem_cons_self,
    by rw [push.bank];exact Function.update_self ..,by rw [push.heap,Finmap.lookup_insert],key,
    Op.live_move both ?_,extra,rest⟩
  intro x m
  rw [key] at m
  exact projected rest _ ((extra.domain _).mpr (.inl (List.mem_append_left _
    (List.mem_append_left _ m))))


def markedBase (base : Heap) (s : State) :=
  base.insert (fresh s) (marker (saved s (arg 3)))

theorem mark_frame (lay : Layout base s js [] bottom)
    (active : PresentJobs x sd τ h s js) :
    Region (markedBase base s) base [fresh s] ∧
    Layout (markedBase base s) (marked s) js [] (.ptr (fresh s)) ∧
    PresentJobs x sd τ h (marked s) js := by
  obtain ⟨⟨_,sp,keys⟩,nd,_,work,cur,zero,_⟩ := lay
  have reg := Region.of_split sp keys nd
  have off (i) (m : i ∈ footprint js []) : i ≠ fresh s := by
    intro e
    exact fresh_free s (e ▸ (reg.domain _).mpr (.inl m))
  have move (i) (m : i ∈ footprint js []) :
      (marked s).heap.lookup i = s.heap.lookup i :=
    Finmap.lookup_insert_of_ne _ (off _ m)
  have new : Region (marked s).heap (markedBase base s) (footprint js []) := by
    refine ⟨nd,?_,?_,?_⟩
    · intro i m
      simp [markedBase,off _ m,reg.free _ m]
    · intro i
      simp only [marked,markedBase,Finmap.mem_insert,reg.domain]
      tauto
    intro i row rd
    by_cases e : i = fresh s
    · subst i
      simpa only [markedBase,marked,Finmap.lookup_insert] using rd
    simp only [marked,markedBase,Finmap.lookup_insert_of_ne _ e] at rd ⊢
    exact reg.keep _ _ rd
  have old : Region base base [] := ⟨by simp,by simp,by simp,fun _ _ r => r⟩
  refine ⟨old.insert (fun m => fresh_free s ((reg.domain _).mpr (.inr m))) _,
    ⟨new.split,nd,by simp,Phase.worklist_move work ?_,(marked_head _).trans cur,?_,?_,True.intro⟩,?_⟩
  · intro i m _ rd
    exact (move i (by simpa [footprint] using m)).trans rd
  · rw [marked_bank,Function.update_of_ne (by decide : arg 9 ≠ arg 3),zero]
  · rw [stack_empty,marked_bank,Function.update_self]
  intro job m
  obtain ⟨res,bracket⟩ := active _ m
  have eq (i) (hi : i ∈ job.z.ids) := move i (List.mem_flatMap.mpr
    ⟨_,List.mem_append_left _ (List.mem_map_of_mem m),hi⟩)
  refine ⟨res.move eq ?_,by simpa only [Straddles,field,eq _ (by simp [site_parts] : job.z.addr ∈ job.z.ids)] using bracket⟩
  simp +decide [marked_bank]

end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
