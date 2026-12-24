module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RayMatch
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Support
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp DisjointCoreTwoPhase.Scan

def rayRoutine (back : Bool) : Machine :=
  .seq (port 27) (scanRoutine back) (embed (commit back))

variable {z : SiteData} {back : Bool} {d : Line} {a : Loc} {b : Option Loc}
    {p q l r w stop : Word} {vs : List TaggedPoint} {s : State}

structure RayInput (h : Heap) (z : SiteData) (back : Bool) (d : Line) (a : Loc) (b : Option Loc)
    (p q l r w stop : Word) (vs : List TaggedPoint) : Prop where
  scan : Ready h z back (rayLine d) p q l r w stop vs
  line : (boundary z back).line = some d
  data : h.lookup d.addr = some (lineRow d)
  head : z.addr ≠ d.addr
  end_ : (boundary z back).addr ≠ d.addr
  source : ∃ f, Seed.Contains f h ∧ z.addr ∉ f ∧ (boundary z back).addr ∉ f ∧
    Hit f back (lastAt h back (rayLine d) vs (if back then r else l) .nil)
      (exit (rayLine d) vs .nil) a b

theorem rayRoutine_runs (pos : (low s).reg 0 = .ptr z.addr)
    (input : RayInput s.heap z back d a b p q l r w stop vs) :
    ∃ rt, let y := finished z back d a b rt
    ∃ t k, (rayRoutine back).Runs s t k s.size ∧ saved t = saved s ∧
      (low t).reg 0 = .ptr z.addr ∧
      t.heap = (change s.heap z back p q l r w stop (lastAt s.heap back (rayLine d) vs (if back then r else l) .nil)).insert
        d.addr (lineRow (record d a b rt)) ∧
      t.heap.lookup y.addr = some (siteRow y p q (if back then l else lastAt s.heap back (rayLine d) vs (if back then r else l) .nil)
        (if back then lastAt s.heap back (rayLine d) vs (if back then r else l) .nil else r) w) ∧
      t.heap.lookup (boundary y back).addr = some (boundRow (boundary y back) stop) ∧
      t.heap.lookup d.addr = some (lineRow (record d a b rt)) ∧
      (∀ {S T G τ} {c : PointCertificate S T G}, Geometry τ z back d a b c →
        (boundary y back).matches τ back (.selected c)) ∧
      sliceLen t.heap (back,y) = (rest (rayLine d) vs).length + 1 ∧
      k + siteReserve y + C_slice * (sliceLen t.heap (back,y) - 1) ≤
        siteReserve z + C_slice * sliceLen s.heap (back,z) + 69 := by
  have ne : vs ≠ [] := by
    intro e
    obtain ⟨_,_,_,_,hit⟩ := input.source
    rw [e,lastAt] at hit
    cases hit
  obtain ⟨u,k,one,bank,heap,cur,bit,last,len,fr,fee⟩ := scanRoutine_runs pos input.scan ne
  let e := boundary z back
  let v := updated z back
  have eq : boundary v back = establish e := by cases back <;> rfl
  have hd : u.heap.lookup v.addr = some (siteRow v p q (if back then l else (low u).reg 3)
      (if back then (low u).reg 3 else r) w) := by
    rw [heap];cases back <;> exact Finmap.lookup_insert _
  have bd : u.heap.lookup (boundary v back).addr = some (boundRow (boundary v back) stop) := by
    rw [heap,eq]
    exact (Finmap.lookup_insert_of_ne _ input.scan.apart.symm).trans (Finmap.lookup_insert _)
  have rd : u.heap.lookup d.addr = some (lineRow d) := by
    rw [heap,change,Finmap.lookup_insert_of_ne _ input.head.symm,
      Finmap.lookup_insert_of_ne _ input.end_.symm,input.data]
  have hit : Hit u.heap back ((low u).reg 3) ((low u).reg 2) a b := by
    rw [last,bit,heap]
    obtain ⟨f,inc,h₀,h₁,h⟩ := input.source
    apply h.mono
    intro i row lk
    have m := Finmap.mem_of_lookup_eq_some lk
    have i₀ : i ≠ z.addr := fun e => h₀ (e ▸ m)
    have i₁ : i ≠ (boundary z back).addr := fun e => h₁ (e ▸ m)
    rw [change,Finmap.lookup_insert_of_ne _ i₀,Finmap.lookup_insert_of_ne _ i₁,inc _ _ lk]
  have ptr : (low u).reg 0 = .ptr v.addr := by cases back <;> exact cur
  have line : (boundary v back).line = some d := by rw [eq];exact input.line
  obtain ⟨j,rt,two,post,i,_⟩ := commit_runs ptr hd bd line rd hit
  refine ⟨rt,?_⟩
  intro y
  obtain ⟨t,go,out,keep⟩ := embed_runs two
  have he : t.heap = u.heap.insert d.addr (lineRow (record d a b rt)) :=
    (congrArg Store.heap out).trans post
  have dl : sliceLen t.heap (back,y) = (rest (rayLine d) vs).length + 1 := by
    rw [he,heap,change,Finmap.insert_insert_of_ne _ input.head,
      Finmap.insert_insert_of_ne _ input.end_]
    have g := fr d input.line (lineRow (record d a b rt))
    cases back <;> exact g
  have size : siteReserve y = siteReserve v := by cases back <;> rfl
  refine ⟨t,_,(Routine.seq_runs (port 27) one go).mono le_rfl
    (max_le le_rfl one.output_size),keep.trans bank,?_,?_,?_,?_,?_,
    fun geom => geom.matches,dl,?_⟩
  · rw [out,i];cases back <;> rfl
  · rw [← last,he,heap]
  · rw [← last,he]
    have h := (Finmap.lookup_insert_of_ne (b:=lineRow (record d a b rt)) u.heap input.head)
    cases back <;> exact h.trans hd
  · rw [he]
    have h := (Finmap.lookup_insert_of_ne (b:=lineRow (record d a b rt)) u.heap input.end_)
    rw [eq] at bd
    have lineEq : e.line = some d := input.line
    have row : boundRow (establish e) stop = boundRow (installHit e d a b rt) stop := by
      simp [boundRow,establish,installHit,lineEq,record]
    rw [row] at bd
    cases back <;> exact h.trans bd
  · rw [he];exact Finmap.lookup_insert _
  rw [dl,← len,size]
  unfold v
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
