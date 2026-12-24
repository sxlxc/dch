module

public import DCH.Merger.CreateShortcuts
import Mathlib.Tactic

/-! A maximal run behind an old shortcut contributes only its first input,
one middle witness and its last input. Marker-gap renewal only asks for
the extreme inputs and whether the run contains at least three points. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.ShortcutRuns
open Set Overlay MarkerGap CreateShortcuts
open scoped Classical

def compress : List Point → List Point
  | a::b::c::cs => [a,b,(c::cs).getLast (by simp)]
  | L => L

structure Same (L R : List Point) : Prop where
  head : L.head?=R.head?
  last : L.getLast?=R.getLast?
  count : min 3 L.length=min 3 R.length

theorem Same.refl (L : List Point) : Same L L := ⟨rfl,rfl,rfl⟩

theorem Same.append {L R L' R' : List Point} (a : Same L R) (b : Same L' R') :
    Same (L++L') (R++R') := by
  refine ⟨by simp [a.head,b.head],by simp [a.last,b.last],?_⟩
  have := a.count;have := b.count;simp only [List.length_append];omega

theorem compress_same (L : List Point) : Same (compress L) L := by
  match L with
  | [] | [_] | [_,_] => exact Same.refl _
  | a::b::c::cs =>
    refine ⟨rfl,?_,?_⟩
    · simp [compress,List.getLast?_eq_some_getLast]
    · simp [compress]

theorem compress_size (L : List Point) : (compress L).length≤3 := by
  match L with | [] | [_] | [_,_] | _::_::_::_ => simp [compress]

theorem compress_sublist (L : List Point) : (compress L).Sublist L := by
  match L with
  | [] | [_] | [_,_] => exact List.Sublist.refl _
  | a::b::c::cs =>
    apply List.Sublist.cons_cons;apply List.Sublist.cons_cons
    exact List.singleton_sublist.mpr (List.getLast_mem ..)

def endpoints (a b : Option Point) : Option Shortcut :=
  match a,b with
  | some x,some z => if h : x.1<z.1 then some ⟨x,z,h⟩ else none
  | _,_ => none

theorem cut_read (L : List Point) : cutRun L=if 3≤L.length then endpoints L.head? L.getLast? else none := by
  match L with
  | [] | [_] | [_,_] => rfl
  | a::b::c::cs =>
    simp only [List.length_cons,show 3≤cs.length+1+1+1 by omega,ite_true,cutRun,List.head?_cons]
    rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_cons_of_ne_nil (by simp),List.getLast?_eq_some_getLast (by simp)]
    rfl

theorem Same.cut {L R : List Point} (same : Same L R) : cutRun L=cutRun R := by
  rw [cut_read,cut_read,same.head,same.last];have := same.count
  by_cases large : 3≤L.length
  · simp [large,show 3≤R.length by omega]
  · simp [large,show ¬3≤R.length by omega]

structure Block where
  points : List Point
  guard : Option CutGuard

def columns (blocks : List Block) := blocks.flatMap Block.points
def data (parts : List (List Point)) := parts.flatten

inductive Fits (G : List CutGuard) : List Block → List (List Point) → Prop where
  | nil : Fits G [] []
  | vertex {p tail rest} (more : Fits G tail rest) : Fits G (⟨[p],none⟩::tail) ([p]::rest)
  | hidden {g L tail rest} (member : g∈G) (inside : ∀p∈L,p.1∈Icc g.lo g.hi) (more : Fits G tail rest) :
      Fits G (⟨compress L,some g⟩::tail) (L::rest)

theorem Fits.length {G blocks parts} (fit : Fits G blocks parts) : (columns blocks).length≤3*blocks.length := by
  induction fit with
  | nil => simp [columns]
  | vertex more ih => simp only [columns,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢;omega
  | @hidden g L tail rest _ _ more ih =>
    have n := compress_size L
    simp only [columns,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢;omega

theorem Fits.sublist {G blocks parts} (fit : Fits G blocks parts) : (columns blocks).Sublist (data parts) := by
  induction fit with
  | nil => exact .slnil
  | vertex _ ih => exact ih.cons_cons _
  | @hidden _ L _ _ _ _ _ ih => exact (compress_sublist L).append ih

private theorem uniform {T H} {G : List CutGuard} (stored : Extents T H G) (marks : List Point) (g : CutGuard)
    (old : g∈G) {S} (m : MarkerGap S T H) (ends : m.lo∈marks ∧ m.hi∈marks)
    {p q : Point} (hp : p.1∈Icc g.lo g.hi) (hq : q.1∈Icc g.lo g.hi) :
    eligibleAt m (guarded T H marks.toFinset) p=eligibleAt m (guarded T H marks.toFinset) q := by
  have live : g.cut∈H := (stored.members _).mpr ⟨g,old,rfl⟩
  have domain : g.cut.extent (upperClosure T)=Icc g.lo g.hi := stored.geometry _ old
  by_cases kept : g.cut∈guarded T H marks.toFinset
  · have a : ¬∀k∈guarded T H marks.toFinset,p.1∉k.extent (upperClosure T) := fun h => h _ kept (domain ▸ hp)
    have b : ¬∀k∈guarded T H marks.toFinset,q.1∉k.extent (upperClosure T) := fun h => h _ kept (domain ▸ hq)
    simp [eligibleAt,a,b]
  · have free (x : Point) (hx : x.1∈Icc g.lo g.hi) (k : Shortcut) (mem : k∈guarded T H marks.toFinset) : x.1∉k.extent (upperClosure T) := by
      obtain ⟨j,jg,defn⟩ := (stored.members _).mp (Finset.mem_filter.mp mem).1
      have diff : g≠j := fun eq => kept ((eq ▸ defn) ▸ mem)
      have ord := (ordered_alternatives stored.order old jg).resolve_left diff
      rw [←defn,stored.geometry j jg];intro bad
      rcases ord with hj|hg
      · exact hj.not_ge (bad.1.trans hx.2)
      · exact hg.not_ge (hx.1.trans bad.2)
    have clear (r : Point) (mem : r∈marks) : r.1∉Icc g.lo g.hi :=
      fun hit => kept (Finset.mem_filter.mpr ⟨live,r,List.mem_toFinset.mpr mem,domain ▸ hit⟩)
    have l := clear _ ends.1;have r := clear _ ends.2
    simp only [eligibleAt,decide_eq_decide]
    refine and_congr ?_ ⟨fun _ => free q hq,fun _ => free p hp⟩
    simp only [slab,mem_Ioo,mem_Icc] at hp hq l r ⊢;grind

theorem Fits.runs {T H G blocks parts} (fit : Fits G blocks parts) (stored : Extents T H G) (marks : List Point)
    {S} (m : MarkerGap S T H) (ends : m.lo∈marks ∧ m.hi∈marks) :
    let pred := eligibleAt m (guarded T H marks.toFinset)
    Same ((columns blocks).filter pred) ((data parts).filter pred) := by
  let pred := eligibleAt m (guarded T H marks.toFinset)
  induction fit with
  | nil => exact Same.refl _
  | @vertex p tail rest _ ih =>
    simp only [columns,List.flatMap_cons,data,List.flatten_cons,List.filter_append] at ih ⊢
    exact (Same.refl _).append ih
  | @hidden g L tail rest mem inside _ ih =>
    simp only [columns,List.flatMap_cons,data,List.flatten_cons,List.filter_append] at ih ⊢
    apply Same.append _ ih
    cases L with
    | nil => exact Same.refl _
    | cons p P =>
      have uni (q) (hm : q∈p::P) : pred q=pred p := uniform stored marks g mem m ends (inside q hm) (inside p List.mem_cons_self)
      by_cases yes : pred p=true
      · have source := List.filter_eq_self.mpr (fun x h => (uni x h).trans yes)
        have compressed := List.filter_eq_self.mpr (fun x h => (uni x ((compress_sublist _).subset h)).trans yes)
        change Same ((compress (p::P)).filter pred) ((p::P).filter pred)
        rw [source,compressed];exact compress_same _
      · have no : pred p=false := Bool.eq_false_iff.mpr yes
        have source := List.filter_eq_nil_iff.mpr (fun x h => Bool.eq_false_iff.mp ((uni x h).trans no))
        have compressed := List.filter_eq_nil_iff.mpr (fun x h => Bool.eq_false_iff.mp ((uni x ((compress_sublist _).subset h)).trans no))
        change Same ((compress (p::P)).filter pred) ((p::P).filter pred)
        rw [source,compressed];exact Same.refl _

end DCH.Merger.ShortcutRuns
