module

public import DCH.Unified.Merger.MergerBands.Prepare
import all DCH.Unified.Merger.SymbolicApply
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Update
open SymbolicApply

private theorem clip_preserves {h : Rows 10} {xs : List Patch.Entry} {w : Word}
    (ys : List Patch.Entry) (a : PatchListRows h w xs) :
    PatchListRows (clipPatchListHeap h ys) w xs := by
  induction ys generalizing h with
  | nil => exact a
  | cons y ys ih =>
    rcases y with ⟨i,p⟩
    cases ys with
    | nil =>
      rw [clipPatchListHeap]
      cases e : h.lookup i with
      | none => exact a
      | some => exact patchListRows_of_updatePatchRoof e none a
    | cons z zs =>
      rcases z with ⟨j,q⟩
      rw [clipPatchListHeap]
      apply ih
      cases e : h.lookup i with
      | none => exact a
      | some =>
        cases l : h.lookup j with
        | none => exact a
        | some v => exact patchListRows_of_updatePatchRoof e (some (v 3)) a

private theorem patch_lift {h g : Rows 10} {w : Word} {xs : List Patch.Entry}
    (a : PatchListRows h w xs)
    (inc : ∀ i ∈ xs.map Prod.fst, g.lookup i = h.lookup i) : PatchListRows g w xs := by
  induction xs generalizing w with
  | nil => cases w <;> exact a
  | cons x xs ih =>
    cases w with
    | nil | scalar => contradiction
    | ptr i =>
      obtain ⟨rfl,r,lk,c,d,t,l,tail,nd⟩ := a
      exact ⟨rfl,r,(inc _ List.mem_cons_self).trans lk,c,d,t,l,
        ih tail (fun j m => inc j (.tail _ m)),nd⟩

theorem Edit.Ready.roof {e : Edit} {pool : Finset Point} {s : Store ApplyRegs 10}
    (a : e.Ready pool s) :
    PatchListRows (e.heap s.heap) (patchNextWord e.patch) e.patch := by
  let alive := centerSurvived e.c0 e.c1 e.c2 e.patch
  have dis (i) (m : retireCenterAddr e.c1 alive = some i) : i ∉ e.patch.map Prod.fst := by
    cases eq : e.c1 with
    | none => simp [retireCenterAddr,eq] at m
    | some c =>
      rcases c with ⟨j,k⟩
      cases f : alive with
      | true => simp [retireCenterAddr,eq,f] at m
      | false =>
        simp [retireCenterAddr,eq,f] at m
        subst i;exact a.away _ _ eq
  have kept := retireCenterHeap_patchListRows e.c1 alive
    (patchMarkedHeap_patchListRows e.c0 e.c1 e.c2 s.heap e.patch e.patch a.rows) dis
  have clip := clip_preserves e.patch (patchListRows_clearedRows kept a.dis)
  apply patch_lift clip
  intro i m
  have hdr := a.header
  unfold Edit.heap applyResultHeap clipRoofHeap updateRoofHeaderHeap
  cases eq : e.hdr with
  | none => rfl
  | some j =>
    simp only [eq] at hdr
    have ne : i ≠ j := fun e => hdr.2.2.2.1 (e ▸ m)
    dsimp only
    split
    · rfl
    exact Finmap.lookup_insert_of_ne _ ne

theorem patch_path {h : Rows 10} {w : Word} {xs : List Patch.Entry}
    (a : PatchListRows h w xs) :
    w = Arena.front (xs.map Prod.fst) .nil ∧ (xs.map Prod.fst).Nodup ∧
      Arena.SpineAt (F:=8) 4 h (xs.map Prod.fst) := by
  induction xs generalizing w with
  | nil => cases w with
    | nil => exact ⟨rfl,by simp,trivial⟩
    | ptr | scalar => contradiction
  | cons x xs ih =>
    cases w with
    | nil | scalar => contradiction
    | ptr i =>
      obtain ⟨rfl,r,lk,_,_,_,_,tail,nd⟩ := a
      obtain ⟨eq,_,rest⟩ := ih tail
      exact ⟨rfl,nd,⟨r,lk,eq⟩,rest⟩

/-- The active roof lives in the patch records. Its independent field-4
thread remains available after marking and clipping. Once detached, the
entire roof can be released without allocating an ownership tape. -/
def retireRoof : CertRefine.Program :=
  .seq 8 (rClear (Arena.null 12)) (Arena.sweepFrom 12 8 4)

theorem retireRoof_runs {s : Mem} {xs : List Patch.Entry}
    (a : PatchListRows s.heap (s.reg (Arena.head 12)) xs) :
    ∃ t, retireRoof.Runs s t (4*xs.length+3) s.size ∧
      t.heap = Arena.clearedRows s.heap (xs.map Prod.fst) ∧
      t.heap.keys = s.heap.keys \ (xs.map Prod.fst).toFinset := by
  obtain ⟨first,nd,path⟩ := patch_path a
  let u := s.put (Arena.null 12) .nil
  obtain ⟨t,run,heap,_⟩ := Arena.sweepFrom_runs 4 (R:=12) (F:=8) u _ nd path
    (by simpa +decide [u,Store.put] using first) (by simp [u,Store.put])
  rw [List.length_map] at run
  refine ⟨t,(Routine.seq_runs 8 (rClear_runs s (Arena.null 12)) run).mono
    (by omega) (max_le le_rfl le_rfl),heap,?_⟩
  rw [heap,Arena.clearedRows_keys];rfl

private theorem guard_tag {base g : Rows 10} {gs : List SymbolicCreate.SymCutGuard}
    {ads : List ℕ} (cells : SymbolicCreate.GuardCells base g gs ads) :
    ∀ i ∈ ads, ∃ r j, g.lookup i = some r ∧ r 0 = .ptr j := by
  induction gs generalizing ads with
  | nil => cases ads with
    | nil => simp
    | cons => contradiction
  | cons x gs ih =>
    cases ads with
    | nil => contradiction
    | cons a ads =>
      obtain ⟨⟨r,j,_,_,lk,ptr,_⟩,tail⟩ := cells
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨r,j,lk,ptr⟩
      exact ih tail i m

private theorem patch_tag {h : Rows 10} {w : Word} {xs : List Patch.Entry}
    (a : PatchListRows h w xs) :
    ∀ i ∈ xs.map Prod.fst, ∃ r x, h.lookup i = some r ∧ r 0 = .scalar x := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih =>
    cases w with
    | nil | scalar => contradiction
    | ptr i =>
      obtain ⟨rfl,r,lk,p,_,_,_,tail,_⟩ := a
      intro j m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨r,_,lk,p⟩
      exact ih tail j m

theorem Loaded.survives {side : Bool} {l r : Option TaggedPoint} {L : List Point}
    {pool : Finset Point} {s u : Mem} {a : Fin ApplyRegs → Word} {cache : Cache}
    {xs : List Patch.Entry} {core frame g k : Rows 10} {v m b : Renew.Port}
    {d : Fin SymbolicCreate.CreateRegs → Word} {w : Renew.Window} {t : Renew.Machine}
    (loaded : Loaded side l r L pool s u a cache xs)
    (tapes : Renew.Local v m b d ((cache.edit xs).heap u.heap) w (core ∪ frame))
    (installed : Renew.Installed t w (core ∪ frame) g k)
    (old : frame.keys ⊆ s.heap.keys) :
    PatchListRows (g ∪ k ∪ core) (u.reg 0) xs := by
  obtain ⟨patch,_,sep,_,chain⟩ := loaded.rows
  obtain ⟨guards,ads,heap,_,keys,_,_,_,_,cells⟩ := tapes.guards
  have rows : PatchListRows ((cache.edit xs).heap u.heap) (u.reg 0) xs := by
    rw [(chain.stored (f:=patch) (fun _ _ => id)).1]
    exact loaded.edit.roof
  rw [heap] at rows
  apply patch_lift rows
  intro i m
  have here : i ∈ patch.keys := by rw [chain.keys];exact List.mem_toFinset.mpr m
  have outside : i ∉ frame := fun z => sep i here (old z)
  obtain ⟨r,x,lk,tag⟩ := patch_tag rows i m
  have ng : i ∉ guards := by
    intro h
    have a : i ∈ ads := by rw [← List.mem_toFinset,← keys];exact h
    obtain ⟨y,j,rd,p⟩ := guard_tag cells _ a
    rw [Finmap.lookup_union_left h,rd] at lk
    obtain rfl := Option.some.inj lk
    simp [p] at tag
  have live : i ∈ core := by
    have z := Finmap.mem_of_lookup_eq_some lk
    rw [Finmap.mem_union,Finmap.mem_union] at z
    exact (z.resolve_left ng).resolve_right outside
  rw [Finmap.lookup_union_right (fun h => (rows_disjoint_union_right.mp installed.sep).1 _ h live),
    Finmap.lookup_union_right ng,Finmap.lookup_union_left live]

end Update
end DCH.Unified.Merger.MergerBands
