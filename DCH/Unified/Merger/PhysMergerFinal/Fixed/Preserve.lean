module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Physical
import Mathlib.Tactic

/-! Only the hit fields of one descriptor may change. The site header, both bound records, splitter tree and remaining worklist are unaffected. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Fixed
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {v r q : State} {y x : SiteData} {g g' : Heap} {a : Enclosed w t}
  {pre post ys zs : List SiteData} {j : ℕ}

open CutList

def Fields (y x : SiteData) :=
  x = {y with lo := x.lo, hi := x.hi} ∧ x.ids = y.ids

theorem Fields.trans (one : Fields y x) (two : Fields x z) : Fields y z := by
  refine ⟨two.1.trans ?_,two.2.trans one.2⟩
  rw [one.1]

theorem Fields.addr (one : Fields y x) : x.addr = y.addr := by rw [one.1]

theorem Fields.reserve (one : Fields y x) : siteReserve x = siteReserve y := by rw [one.1];rfl

def Head (g : Heap) (y : SiteData) (next : Word) :=
  ∃ p q l r a b, g.lookup y.addr = some (siteRow y p q l r next) ∧
    g.lookup y.lo.addr = some (boundRow y.lo a) ∧ g.lookup y.hi.addr = some (boundRow y.hi b)

variable {next : Word}

theorem Head.site (hd : Head g y next) (pay : Launch.StampedAt a g y) (east : Bool) :
    Meter.Site g y east := by
  obtain ⟨_,_,_,_,_,_,read,lo,hi⟩ := hd
  refine ⟨⟨_,read,by cases east <;> rfl⟩,?_,?_⟩
  · cases east; exact ⟨_,lo⟩; exact ⟨_,hi⟩
  intro l m
  apply pay.lines
  cases east; exact .inl m; exact .inr m

structure Preserved (g g' : Heap) (y x : SiteData) : Prop where
  fields : Fields y x
  keys : g'.keys = g.keys
  away : ∀ i ∉ y.ids, g'.lookup i = g.lookup i
  head : ∀ next, Head g y next → Head g' x next

theorem Preserved.trans {g'' : Heap} (p : Preserved g g' y x) (q : Preserved g' g'' x z) :
    Preserved g g'' y z :=
  ⟨p.fields.trans q.fields,q.keys.trans p.keys,fun i h =>
    (q.away i (by rw [p.fields.2];exact h)).trans (p.away i h),fun _ hd => q.head _ (p.head _ hd)⟩

theorem Preserved.inc (p : Preserved g g' y x) (inc : Contains w.ext g)
    (off : ∀ i ∈ y.ids, i ∉ w.ext) : Contains w.ext g' := by
  intro i row rd
  rw [p.away _ (fun m => off _ m (Finmap.mem_of_lookup_eq_some rd))]
  exact inc _ _ rd

theorem Change.preserve (act : Change g g' y east x) (nd : y.ids.Nodup)
    (pay : Launch.StampedAt a g y) : Preserved g g' y x ∧ Launch.StampedAt a g' x := by
  rcases act with ⟨rfl,rfl⟩|⟨l,c,d,kind,m,rfl,rfl⟩
  · exact ⟨⟨⟨rfl,rfl⟩,rfl,fun _ _ => rfl,fun _ h => h⟩,pay⟩
  have live : Refresh.Live y east l := ⟨nd,m⟩
  obtain ⟨_,_,_,head,lo,hi,other⟩ := live.split
  let r := DisjointCoreTwoPhase.Scan.record l c (some d) none
  let z := revised y east l c d
  let g' := g.insert l.addr (lineRow r)
  have address : z.addr = y.addr := by cases east <;> rfl
  have shape : Fields y z := by
    refine ⟨by cases east <;> rfl,?_⟩
    cases east <;> simp [DisjointCoreFront.boundary] at m <;>
      simp [z,SiteData.ids,revised,DisjointCoreTwoPhase.Scan.finished,
        DisjointCoreTwoPhase.Scan.installHit,DisjointCoreTwoPhase.Scan.record,m]
  have header (p q a b next : Word) (read : g.lookup y.addr = some (siteRow y p q a b next)) :
      g'.lookup z.addr = some (siteRow z p q a b next) := by
    rw [address,show g' = _ from rfl,Finmap.lookup_insert_of_ne _ head.symm]
    cases east <;> exact read
  have lines : ∀ line, line ∈ z.lo.line ∨ line ∈ z.hi.line →
      g'.lookup line.addr = some (lineRow line) := by
    have here : g'.lookup r.addr = some (lineRow r) := Finmap.lookup_insert ..
    intro line mem
    cases east
    · rcases mem with m|m
      · obtain rfl : r = line := Option.some.inj m;exact here
      rw [show g' = _ from rfl,Finmap.lookup_insert_of_ne _ (other _ m)]
      exact pay.lines _ (.inr m)
    rcases mem with m|m
    · rw [show g' = _ from rfl,Finmap.lookup_insert_of_ne _ (other _ m)]
      exact pay.lines _ (.inl m)
    obtain rfl : r = line := Option.some.inj m;exact here
  have store : Contains z.storage g' := by
    rw [show z.storage = y.storage by cases east <;> rfl]
    intro i row rd
    have away : i ≠ l.addr := fun eq => Trim.fixed_off nd live.mem.2
      (eq ▸ Finmap.mem_of_lookup_eq_some rd)
    rw [show g' = _ from rfl,Finmap.lookup_insert_of_ne _ away]
    exact pay.storage _ _ rd
  have same (a b : Word) : boundRow z.lo a = boundRow y.lo a ∧ boundRow z.hi b = boundRow y.hi b := by
    cases east <;> simp [DisjointCoreFront.boundary] at m kind <;>
      simp [z,boundRow,revised,DisjointCoreTwoPhase.Scan.finished,kind,
        DisjointCoreTwoPhase.Scan.installHit,DisjointCoreTwoPhase.Scan.record,m]
  refine ⟨⟨shape,?_,?_,?_⟩,?_⟩
  · rw [DCH.Unified.JoinDelete.keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr
      (Finmap.mem_of_lookup_eq_some (pay.lines _ live.in_lines)))]
  · intro i off
    exact Finmap.lookup_insert_of_ne _ (fun eq => off (eq.symm ▸ List.mem_append_left _ live.mem.2))
  · rintro next ⟨_,_,_,_,a,b,read,low,high⟩
    refine ⟨_,_,_,_,a,b,header _ _ _ _ _ read,?_,?_⟩
    · rw [(same a b).1,show (revised y east l c d).lo.addr = y.lo.addr by cases east <;> rfl,
        Finmap.lookup_insert_of_ne _ lo.symm];exact low
    rw [(same a b).2,show (revised y east l c d).hi.addr = y.hi.addr by cases east <;> rfl,
      Finmap.lookup_insert_of_ne _ hi.symm];exact high
  obtain ⟨p,q,n,read,tree⟩ := pay.header
  refine ⟨store,⟨p,q,n,header _ _ _ _ _ read,?_⟩,?_,?_,lines,?_,?_,?_⟩
  all_goals cases east <;> first | exact tree | exact pay.closed | exact pay.flags | exact pay.plain | exact pay.length | exact pay.inner

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
