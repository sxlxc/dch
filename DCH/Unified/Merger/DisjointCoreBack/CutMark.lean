module
public import DCH.Unified.Merger.DisjointCoreBack.CutHook
public import DCH.Unified.Merger.DisjointCoreCreate.MarkBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate InitLane SymbolicCreate
namespace Slab

def retiredMark (old : List ℕ) : Word → Prop
  | .ptr i => i ∈ old
  | _ => False

def rewriteField (j : Fin 10) (change : Word → Word) (h : Heap) (i : ℕ) : Heap :=
  match h.lookup i with
  | none => h
  | some r => updField h (some i) j (change (r j))

def rewriteRows (j : Fin 10) (change : Word → Word) (h : Heap) (ids : List ℕ) : Heap :=
  ids.foldl (rewriteField j change) h

/-- A surviving target is readable and its mark is outside every fresh write run. -/
def MarksReady (h : Heap) (old : List ℕ) (vs : List Loc)
    (fresh : List SymShortcut) : Prop :=
  ∀ v ∈ vs, ∀ r, h.lookup v.addr = some r →
    r 7 = .nil ∨ ∃ i, r 7 = .ptr i ∧
      (i ∈ old ∨
        (∃ q, h.lookup i = some q ∧ q 3 ≠ .scalar 1) ∧
        ∀ cs ws, cs.map Cut.symbolic = fresh → Mark.Trace false vs cs ws →
          v.addr ∉ Mark.keys ws)

def clearWord (old : List ℕ) (w : Word) : Word :=
  if retiredMark old w then .nil else w

def clearRetired (h : Heap) (old : List ℕ) (vs : List Loc) : Heap :=
  rewriteRows 7 (clearWord old) h (vs.map Loc.addr)

def tagRetired (h : Heap) (old : List ℕ) : Heap :=
  rewriteRows 3 (fun _ => .scalar 1) h old

@[simp] theorem clearWord_idem (old : List ℕ) (w : Word) :
    clearWord old (clearWord old w) = clearWord old w := by
  by_cases m : retiredMark old w
  · have eq : clearWord old w = .nil := ite_eq_left m
    rw [eq]
    simp [clearWord,retiredMark]
  · have eq : clearWord old w = w := ite_eq_right m
    rw [eq,eq]

private theorem rewriteField_lookup (j : Fin 10) (change : Word → Word) (h : Heap) (i k : ℕ) :
    (rewriteField j change h i).lookup k = (h.lookup k).map
      (fun r => if k = i then Function.update r j (change (r j)) else r) := by
  by_cases e : k = i
  · subst k
    cases rd : h.lookup i <;> simp [rewriteField, rd, updField_lookup_self]
  cases rd : h.lookup i <;> simp [rewriteField, rd, e, updField_lookup_ne, Ne.symm e]

theorem rewriteRows_lookup {j : Fin 10} {change : Word → Word}
    (idem : ∀ w, change (change w) = change w) (h : Heap) (ids : List ℕ) (i : ℕ) :
    (rewriteRows j change h ids).lookup i = (h.lookup i).map
      (fun r => if i ∈ ids then Function.update r j (change (r j)) else r) := by
  induction ids generalizing h with
  | nil => simp [rewriteRows]
  | cons a ids ih =>
    rw [show rewriteRows j change h (a::ids) = rewriteRows j change (rewriteField j change h a) ids from rfl,
      ih, rewriteField_lookup]
    cases rd : h.lookup i <;> by_cases e : i = a <;> by_cases m : i ∈ ids <;>
      simp [e,m,idem,Function.update_idem]

theorem clearRetired_lookup (h : Heap) (old : List ℕ) (vs : List Loc) (i : ℕ) :
    (clearRetired h old vs).lookup i = (h.lookup i).map
      (fun r => if i ∈ vs.map Loc.addr then Function.update r 7 (clearWord old (r 7)) else r) :=
  rewriteRows_lookup (clearWord_idem old) h _ i

theorem tagRetired_lookup (h : Heap) (old : List ℕ) (i : ℕ) :
    (tagRetired h old).lookup i = (h.lookup i).map
      (fun r => if i ∈ old then Function.update r 3 (.scalar 1) else r) :=
  rewriteRows_lookup (j:=3) (change:=fun _ => Word.scalar 1) (fun _ => rfl) h old i

@[simp] theorem rewriteRows_keys (j : Fin 10) (change : Word → Word) (h : Heap) (ids : List ℕ) :
    (rewriteRows j change h ids).keys = h.keys := by
  induction ids generalizing h with
  | nil => rfl
  | cons a ids ih =>
    change (rewriteRows j change (rewriteField j change h a) ids).keys = _
    rw [ih]
    unfold rewriteField
    split <;> simp

@[simp] theorem clear_keys (h : Heap) (old : List ℕ) (vs : List Loc) :
    (clearRetired h old vs).keys = h.keys := rewriteRows_keys ..

@[simp] theorem tag_keys (h : Heap) (old : List ℕ) : (tagRetired h old).keys = h.keys :=
  rewriteRows_keys ..

theorem clear_away {h : Heap} {old : List ℕ} {vs : List Loc} {i : ℕ} (n : i ∉ vs.map Loc.addr) :
    (clearRetired h old vs).lookup i = h.lookup i := by
  rw [clearRetired_lookup]
  simp [n]

theorem clear_preserving {h : Heap} {old : List ℕ} {vs : List Loc} {i : ℕ} {r : Row}
    (rd : h.lookup i = some r) (safe : ¬ retiredMark old (r 7)) :
    (clearRetired h old vs).lookup i = some r := by
  rw [clearRetired_lookup,rd]
  simp [clearWord,safe]

theorem clear_keep {h : Heap} {i : ℕ} {r : Row} (old : List ℕ) (vs : List Loc)
    (lk : h.lookup i = some r) :
    ∃ q, (clearRetired h old vs).lookup i = some q ∧ ∀ j : Fin 10, j ≠ 7 → q j = r j := by
  rw [clearRetired_lookup,lk]
  by_cases m : i ∈ vs.map Loc.addr
  · exact ⟨Function.update r 7 (clearWord old (r 7)),by simp [m],fun j n => Function.update_of_ne n ..⟩
  exact ⟨r,by simp [m],fun _ _ => rfl⟩

theorem clear_union {a f : Heap} {old : List ℕ} {vs : List Loc} (sep : a.Disjoint f)
    (live : ∀ v ∈ vs, v.addr ∈ f) :
    clearRetired (a ∪ f) old vs = a ∪ clearRetired f old vs := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ a
  · have off : i ∉ vs.map Loc.addr := by
      rintro m'
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m'
      exact sep _ m (live v mv)
    rw [clear_away off,Finmap.lookup_union_left m,Finmap.lookup_union_left m]
  rw [clearRetired_lookup,Finmap.lookup_union_right m,Finmap.lookup_union_right m,clearRetired_lookup]

theorem tag_union {a f : Heap} {old : List ℕ} (live : ∀ i ∈ old, i ∈ a) :
    tagRetired (a ∪ f) old = tagRetired a old ∪ f := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ a
  · have m' : i ∈ tagRetired a old := by
      rwa [← Finmap.mem_keys,tag_keys,Finmap.mem_keys]
    rw [tagRetired_lookup,Finmap.lookup_union_left m,Finmap.lookup_union_left m',tagRetired_lookup]
  have off : i ∉ old := fun e => m (live i e)
  have m' : i ∉ tagRetired a old := by rwa [← Finmap.mem_keys,tag_keys,Finmap.mem_keys]
  rw [tagRetired_lookup,Finmap.lookup_union_right m,Finmap.lookup_union_right m']
  simp [off]

def tagStep : Micro := .seq (.write 5 3 4) (.read 5 2 5)
def tagSweep := repeatWhileNeq 5 8 8 (tagStep.toRoutine 8)

private theorem track_update {h : Heap} {cs : List Cut} (a : Mark.track h cs)
    (i : ℕ) (j : Fin 10) (w : Word) (j0 : 0 ≠ j) (j1 : 1 ≠ j) (j2 : 2 ≠ j) :
    Mark.track (updField h (some i) j w) cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,rd,l,r',n⟩,rest⟩ := a
    by_cases e : c.addr = i
    · refine ⟨⟨Function.update r j w, ?_, ?_, ?_, ?_⟩, ih rest⟩
      · rw [e] at rd ⊢
        exact updField_lookup_self j w rd
      · exact (Function.update_of_ne j0 ..).trans l
      · exact (Function.update_of_ne j1 ..).trans r'
      exact (Function.update_of_ne j2 ..).trans n
    exact ⟨⟨r,(updField_lookup_ne j w (by simpa using Ne.symm e)).trans rd,l,r',n⟩,ih rest⟩

theorem tagSweep_runs {s : Mem} {cs : List Cut} (a : Mark.track s.heap cs)
    (cur : s.reg 5 = Mark.frontCut cs) (nil : s.reg 8 = .nil) (tag : s.reg 4 = .scalar 1) :
    ∃ t, tagSweep.Runs s t (5*cs.length+1) s.size ∧
      t.heap = tagRetired s.heap (cs.map Cut.addr) ∧ ∀ i : Fin 16, i ≠ 5 → t.reg i = s.reg i := by
  induction cs generalizing s with
  | nil => exact ⟨s,whileNeq_done (cur.trans nil.symm),rfl,fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨⟨r,lk,_,_,next⟩,tail⟩ := a
    change s.reg 5 = .ptr c.addr at cur
    let t : Mem := ⟨(s.put 5 (Mark.frontCut cs)).reg, updField s.heap (some c.addr) 3 (.scalar 1)⟩
    have ev : tagStep.exec s = some t := by
      simp +decide [tagStep,Step.exec,cur,lk,next,tag,t,updField,Store.put]
    have one : (tagStep.toRoutine 8).Runs s t 3 s.size := (Step.sound _ _ ev).1
    have more := track_update tail c.addr 3 (.scalar 1) (by decide) (by decide) (by decide)
    have keep (i : Fin 16) (ne : i ≠ 5) : t.reg i = s.reg i := Function.update_of_ne ne ..
    obtain ⟨u,go,hp,regs⟩ := ih more rfl ((keep 8 (by decide)).trans nil) ((keep 4 (by decide)).trans tag)
    have ne : s.reg 5 ≠ s.reg 8 := by simp [cur,nil]
    have sz := one.output_size
    exact ⟨_,(whileNeq_step ne one go).mono (by simp;omega) (by omega),
      hp.trans (by simp [tagRetired,rewriteRows,rewriteField,lk,t]),
      fun i n => (regs i n).trans (keep i n)⟩

/-- Stop at the supplied last locator, whose successor is still connected. -/
def clearIfRetired : Micro :=
  .ifEq 2 8 .skip (.seq (.read 2 3 3) (.ifEq 3 4 (.write 6 7 8) .skip))

def advanceLane : Micro := .ifEq 6 11 (.clear 6) (.read 6 1 6)

def clearStep : Micro := .seq (.read 6 7 2) (.seq clearIfRetired advanceLane)

def clearSweep := repeatWhileNeq 6 8 8 (clearStep.toRoutine 8)

/-- The last locator may still link to the rest of the lane. -/
def LanePrefix (h : Heap) : List Loc → Prop
  | [] => True
  | v::vs => (∃ r, h.lookup v.addr = some r ∧ (vs ≠ [] → r 1 = first vs)) ∧ LanePrefix h vs

def MarkTargets (h : Heap) (old : List ℕ) (vs : List Loc) : Prop :=
  ∀ v ∈ vs, ∀ r, h.lookup v.addr = some r →
    r 7 = .nil ∨ ∃ i q, r 7 = .ptr i ∧ h.lookup i = some q ∧
      (q 3 = .scalar 1 ↔ i ∈ old)

private theorem rewrite_mark {h : Heap} {old : List ℕ} {v : Loc} {r : Row}
    (rd : h.lookup v.addr = some r) :
    rewriteField 7 (clearWord old) h v.addr =
      if retiredMark old (r 7) then updField h (some v.addr) 7 .nil else h := by
  simp only [rewriteField,rd,clearWord]
  split
  · rfl
  simp only [updField,rd]
  have eq : Function.update r 7 (r 7) = r := by ext j; by_cases e : j = 7 <;> simp [e]
  rw [eq]
  apply Finmap.ext_lookup
  intro i
  by_cases e : i = v.addr
  · subst i; rw [Finmap.lookup_insert,rd]
  exact Finmap.lookup_insert_of_ne _ e

private theorem LanePrefix.clearOne {h : Heap} {old : List ℕ} {v : Loc} {vs : List Loc}
    (a : LanePrefix h vs) : LanePrefix (rewriteField 7 (clearWord old) h v.addr) vs := by
  induction vs with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨⟨r,rd,n⟩,tail⟩ := a
    obtain ⟨q,lk,k⟩ := clear_keep old [v] rd
    exact ⟨⟨q,lk,fun ne => (k 1 (by decide)).trans (n ne)⟩, ih tail⟩

private theorem MarkTargets.clearOne {h : Heap} {old : List ℕ} {v : Loc} {vs : List Loc}
    (a : MarkTargets h old vs) (rd : h.lookup v.addr = some r) :
    MarkTargets (rewriteField 7 (clearWord old) h v.addr) old vs := by
  rw [rewrite_mark rd]
  split
  · intro w mw q lk
    by_cases e : w.addr = v.addr
    · rw [e,updField_lookup_self _ _ rd] at lk
      exact .inl ((congrArg (fun a : Row => a 7) (Option.some.inj lk)).symm.trans (Function.update_self ..))
    rw [updField_lookup_ne _ _ (fun h => e (Option.some.inj h).symm)] at lk
    rcases a w mw q lk with nil | ⟨i,b,ptr,hb,tag⟩
    · exact .inl nil
    by_cases hit : i = v.addr
    · subst i
      rw [rd] at hb
      cases Option.some.inj hb
      exact .inr ⟨_,_,ptr,updField_lookup_self _ _ rd,by rwa [Function.update_of_ne (by decide : (3 : Fin 10) ≠ 7)]⟩
    exact .inr ⟨i,b,ptr,(updField_lookup_ne _ _ (fun h => hit (Option.some.inj h).symm)).trans hb,tag⟩
  exact a

theorem clearSweep_runs {s : Mem} {vs : List Loc} (a : LanePrefix s.heap vs)
    (targets : MarkTargets s.heap old vs)
    (nd : (vs.map Loc.addr).Nodup) (cur : s.reg 6 = first vs)
    (stop : s.reg 11 = optPtr (vs.map Loc.addr).getLast?)
    (nil : s.reg 8 = .nil) (tag : s.reg 4 = .scalar 1) :
    ∃ t, clearSweep.Runs s t (13*vs.length+1) s.size ∧ t.heap = clearRetired s.heap old vs ∧
      ∀ i : Fin 16, i ≠ 2 → i ≠ 3 → i ≠ 6 → t.reg i = s.reg i := by
  induction vs generalizing s with
  | nil => exact ⟨s,whileNeq_done (cur.trans nil.symm),rfl,fun _ _ _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨⟨r,rd,next⟩,tail⟩ := a
    obtain ⟨off,nd'⟩ := List.nodup_cons.mp nd
    change s.reg 6 = .ptr v.addr at cur
    have atStop : s.reg 6 = s.reg 11 ↔ vs = [] := by
      cases vs with
      | nil => simp [cur,stop,optPtr]
      | cons w ws =>
        have last : ((v::w::ws).map Loc.addr).getLast? = ((w::ws).map Loc.addr).getLast? := by
          simp [List.getLast?_eq_some_getLast]
        obtain ⟨i,li⟩ := Option.isSome_iff_exists.mp
          (show (((w::ws).map Loc.addr).getLast?).isSome by simp)
        have ne : v.addr ≠ i := fun e => off (e ▸ List.mem_of_getLast? li)
        rw [cur,stop,last,li]
        simp [optPtr,ne]
    let mid : Mem := s.put 2 (r 7)
    let g := rewriteField 7 (clearWord old) s.heap v.addr
    have update : ∃ u : Mem,
        clearIfRetired.exec mid = some u ∧
        u.heap = g ∧ ∀ i : Fin 16, i ≠ 2 → i ≠ 3 → u.reg i = s.reg i := by
      rcases targets v List.mem_cons_self r rd with n | ⟨i,q,p,hq,tq⟩
      · exact ⟨mid,by simp +decide [clearIfRetired,mid,Step.exec,Store.put,n,nil],
          by simp [g,rewrite_mark rd,n,retiredMark,mid,Store.put],fun j nj _ => Function.update_of_ne nj ..⟩
      let pre := mid.put 3 (q 3)
      have keep (j : Fin 16) (j2 : j ≠ 2) (j3 : j ≠ 3) : pre.reg j = s.reg j :=
        (Function.update_of_ne j3 ..).trans (Function.update_of_ne j2 ..)
      by_cases m : i ∈ old
      · refine ⟨⟨pre.reg,g⟩,?_,rfl,keep⟩
        simp +decide [clearIfRetired,mid,pre,Step.exec,Store.put,p,nil,tag,tq.mpr m,cur,hq,rd,
          g,rewrite_mark rd,retiredMark,m,updField]
      · refine ⟨pre,?_,?_,keep⟩
        · simp +decide [clearIfRetired,mid,Step.exec,Store.put,p,nil,tag,hq,mt tq.mp m,pre]
        · simp [pre,mid,Store.put,g,rewrite_mark rd,p,retiredMark,m]
    obtain ⟨u,eu,hu,keep⟩ := update
    let t := u.put 6 (first vs)
    obtain ⟨r',rd',same⟩ := clear_keep old [v] rd
    have d' : u.heap.lookup v.addr = some r' := hu ▸ rd'
    have ev : clearStep.exec s = some t := by
      have cu := (keep 6 (by decide) (by decide)).trans cur
      have st := (keep 11 (by decide) (by decide)).trans stop
      have stop_ : u.reg 6 = u.reg 11 ↔ vs = [] := by
        rw [cu,st,← cur,← stop]
        exact atStop
      have branch : advanceLane.exec u = some t := by
        by_cases e : vs = []
        · simp [advanceLane,Step.exec,stop_.mpr e,t,e,first,front,optPtr]
        rw [advanceLane,Step.exec,ite_eq_right (mt stop_.mp e)]
        simp [Step.exec,cu,d',same 1 (by decide),next e,t]
      change (Step.exec (.read 6 7 2) s).bind (fun z =>
        (clearIfRetired.exec z).bind advanceLane.exec) = some t
      have read : (Step.read 6 7 2 : Micro).exec s = some mid := by simp [Step.exec,cur,rd,mid]
      rw [read,Option.bind_some,eu,Option.bind_some]
      exact branch
    have one : (clearStep.toRoutine 8).Runs s t 10 s.size := (Step.sound _ _ ev).1
    have keep' (i : Fin 16) (i2 : i ≠ 2) (i3 : i ≠ 3) (i6 : i ≠ 6) :
        t.reg i = s.reg i := (Function.update_of_ne i6 ..).trans (keep i i2 i3)
    have ne : s.reg 6 ≠ s.reg 8 := by simp [cur,nil]
    have heap : t.heap = g := hu
    have sz := one.output_size
    cases vs with
    | nil =>
      have done : t.reg 6 = t.reg 8 := ((keep' 8 (by decide) (by decide) (by decide)).trans nil).symm
      exact ⟨_,(whileNeq_step ne one (whileNeq_done done)).mono (by simp) (by omega),heap,keep'⟩
    | cons w ws =>
      have last : ((v::w::ws).map Loc.addr).getLast? = ((w::ws).map Loc.addr).getLast? := by
        simp [List.getLast?_eq_some_getLast]
      obtain ⟨z,go,hp,k⟩ := ih (s:=t) (heap.symm ▸ tail.clearOne)
        (heap.symm ▸ MarkTargets.clearOne (fun a m => targets a (.tail _ m)) rd) nd' rfl
        (by rw [keep' 11 (by decide) (by decide) (by decide),stop,last])
        ((keep' 8 (by decide) (by decide) (by decide)).trans nil)
        ((keep' 4 (by decide) (by decide) (by decide)).trans tag)
      exact ⟨_,(whileNeq_step ne one go).mono (by simp;omega) (by omega),
        hp.trans (by rw [heap];rfl),fun i a b c => (k i a b c).trans (keep' i a b c)⟩

def paint := RegisterMap.program Mark.routine (Banks.right 16 16)
def colorArgs (vs : List Loc) (w : Word) :=
  (Banks.store (start vs) (Function.update (start vs) 1 w) ∅).reg

theorem paint_runs {h : Heap} {vs : List Loc} {cs : List Cut} {ws : Mark.Writes}
    (a : Mark.path h vs) (b : Mark.track h cs)
    (tags : Mark.Tags h vs cs) (tr : Mark.Trace false vs cs ws) :
    ∃ t, paint.Runs ⟨colorArgs vs (Mark.frontCut cs),h⟩ t (42*vs.length+5) h.keys.card ∧
      t.heap = Mark.applyWrites h ws := by
  obtain ⟨t,run,out⟩ := Mark.routine_runs
    (s:=⟨Function.update (start vs) 1 (Mark.frontCut cs),h⟩) tr tags a b rfl rfl
  exact ⟨_, Banks.right_runs (a:=start vs) run, out⟩

end Slab
end DCH.Unified.Merger.DisjointCoreBack
