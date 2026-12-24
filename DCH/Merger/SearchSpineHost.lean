module

public import DCH.Merger.SearchSpineMount
public import DCH.Merger.Machine.StationLine
import Mathlib.Tactic

/-! The forward stations carry the associated list links as fields at their existing addresses. The partial bijection below gives the abstract names of those fields. No program converts a point into an address. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Physical.PaperReplace.EqualityIndex PointerMachine
variable {S T : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}
  {addr : SiteEnd S T H → ℕ} {port : SiteEnd S T H → EndPort}
  {book : StationStore} {g : Links.Store} {l r : Links.Ref} {m k : Word}

/-- A station and the start of its incident cell occupy the same
record. The last station owns the permanent list header. -/
def Hosts (s : Sites table u w) (addr : SiteEnd S T H → ℕ) (m : Word) (l : Links.Ref) :=
  ∃i∈u::s.records, m=.ptr (addr i) ∧ l=atGuard w.point i.point

theorem station (p : StationLine book addr port ss) (mem : i∈u::ss.records) :
    ∃z,StationNode.Held book addr port i z := by
  obtain ⟨pre,post,rfl⟩ := ss.splitAt i mem
  exact p.split.1.last

theorem Hosts.functional (p : StationLine book addr port ss)
    (x : Hosts ss addr m l) (y : Hosts ss addr m r) : l=r := by
  obtain ⟨i,a,eq,rfl⟩ := x
  obtain ⟨j,b,ej,rfl⟩ := y
  obtain ⟨u,l⟩ := station p a
  obtain ⟨v,r⟩ := station p b
  have same := Word.ptr.inj (eq.symm.trans ej)
  have e : u=v := Option.some.inj (l.read_.symm.trans ((congrArg book same).trans r.read_))
  subst v
  rw [←l.seed.1,←r.seed.1]

theorem Hosts.injective (x : Hosts ss addr m l) (y : Hosts ss addr k l) : m=k := by
  obtain ⟨i,_,rfl,rfl⟩ := x
  obtain ⟨j,_,rfl,h⟩ := y
  have eq : i.point=j.point := by
    unfold atGuard at h
    split at h <;> split at h <;> simp_all
  have same : i=j := SiteEnd.column_injective (congrArg Prod.fst eq)
  rw [same]

theorem Hosts.active (live : Resident g ss rev) (x : Hosts ss addr m l) :
    l=none ∨ ∃z,g.payload l=some z := by
  obtain ⟨e,mem,rfl,rfl⟩ := x
  obtain ⟨pre,post,shape⟩ := ss.splitAt e mem
  let piece : ss.Local e e := ⟨pre,.done _,post,shape⟩
  obtain ⟨a,b,c,eq,_⟩ := piece.cut_archive rev
  obtain ⟨A,a'⟩ := cover piece.before a
  obtain ⟨B,b'⟩ := cover piece.live b
  obtain ⟨C,c'⟩ := cover piece.after c
  obtain ⟨xs,cv,valid⟩ := live
  rw [cv.unique (segments eq a' b' c')] at valid
  rw [←c'.1.terminal]
  cases C with
  | nil => exact .inl rfl
  | cons z zs =>
    exact .inr ⟨z,(valid.live _ _).mpr ⟨List.mem_append_right _ (List.mem_append_right _
      List.mem_cons_self),rfl⟩⟩


/-- A register pointing to a station is already a pointer to its link
fields. These side conditions express the interpretation of an address
and do not perform any table search. -/
structure Alias (s : Sites table u w) (addr : SiteEnd S T H → ℕ) (g : Links.Store)
    (m : Word) (l : Links.Ref) : Prop where
  matches' : Hosts s addr m l
  unambiguous : ∀r,Hosts s addr m r → l=r
  unique : ∀k,Hosts s addr k l → m=k
  live : l=none ∨ ∃z,g.payload l=some z

theorem alias_of (line : StationLine book addr port ss) (live : Resident g ss rev)
    (mem : i∈u::ss.records) (word : m=.ptr (addr i)) :
    Alias ss addr g m (atGuard w.point i.point) := by
  have h : Hosts ss addr m (atGuard w.point i.point) := ⟨i,mem,word,rfl⟩
  exact ⟨h,fun _ => h.functional line,fun _ => h.injective,h.active live⟩

theorem aliases (line : StationLine book addr port ss) (live : Resident g ss rev)
    (part : ss.Local i j) (one : m=.ptr (addr i)) (two : k=.ptr (addr j)) :
    Alias ss addr g m (atGuard w.point i.point) ∧
    Alias ss addr g k (atGuard w.point j.point) := by
  have mem (z : SiteEnd S T H) (in_ : z∈u::(part.before.append part.live).records) :
      z∈u::ss.records := by
    rw [part.same,Sites.append_records,Sites.append_records]
    rw [Sites.append_records] at in_
    simp only [List.mem_cons,List.mem_append] at in_ ⊢
    tauto
  refine ⟨alias_of line live (mem i ?_) one,alias_of line live
    (mem j (part.before.append part.live).last_record) two⟩
  have before := part.before.last_record
  rw [Sites.append_records]
  simp only [List.mem_cons,List.mem_append] at before ⊢
  tauto

end Spine
end DCH.Merger.ReversePatch
