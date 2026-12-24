module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RayPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical
open Shadow (lineWord)

open PerturbCmp SymbolicApply
open FingerTree24Mut (Step)
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
namespace Scan

variable {z : SiteData} {back : Bool} {p q l r w stop : Word} {vs : List TaggedPoint}
    {f g : Heap} {ray : SymShortcut}

theorem path_mono {x : Word} (path : Path f back stop x vs) (inc : Seed.Contains f g) :
    Path g back stop x vs := by
  induction path with
  | done => exact .done
  | step ne lk pay pt _ ih =>
    obtain ⟨row,rd,h⟩ := pt
    exact .step ne (inc _ _ lk) (pay.mono inc) ⟨row,inc _ _ rd,h⟩ ih

theorem changed_length {x : Word} (inc : Seed.Contains f g)
    (a : z.addr ∉ f) (b : (boundary z back).addr ∉ f)
    (ne : z.addr ≠ (boundary z back).addr)
    (path : Path f back stop x vs) (p q l r w : Word) :
    sliceLen (change g z back p q l r w stop x) (back,updated z back) = vs.length := by
  have keep : Seed.Contains f (change g z back p q l r w stop x) := by
    intro i v lk
    have m := Finmap.mem_of_lookup_eq_some lk
    have e : i ≠ z.addr := fun eq => a (eq ▸ m)
    have d : i ≠ (boundary z back).addr := fun eq => b (eq ▸ m)
    rw [change,Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert_of_ne _ d,inc _ _ lk]
  have out := path_mono path keep
  cases back
  · exact sliceLen_eq (back:=false) (z:=updated z false) (p:=p) (q:=q) (l:=x) (r:=r)
      (w:=w) (Finmap.lookup_insert _)
      ((Finmap.lookup_insert_of_ne _ ne.symm).trans (Finmap.lookup_insert _)) out
  exact sliceLen_eq (back:=true) (z:=updated z true) (p:=p) (q:=q) (l:=l) (r:=x)
    (w:=w) (Finmap.lookup_insert _)
    ((Finmap.lookup_insert_of_ne _ ne.symm).trans (Finmap.lookup_insert _)) out

structure Ready (h : Heap) (z : SiteData) (back : Bool) (ray : SymShortcut)
    (p q l r w stop : Word) (vs : List TaggedPoint) : Prop where
  site : h.lookup z.addr = some (siteRow z p q l r w)
  bound : h.lookup (boundary z back).addr = some (boundRow (boundary z back) stop)
  apart : z.addr ≠ (boundary z back).addr
  pending : (boundary z back).kind = .awaiting
  line : MergerReplace.Probe.Line h (lineWord (boundary z back).line) ray
  chain : ∃ f, Seed.Contains f h ∧ z.addr ∉ f ∧ (boundary z back).addr ∉ f ∧
    (∀ d ∈ (boundary z back).line, d.addr ∉ f) ∧ Path f back stop (if back then r else l) vs

/-- The final comparison is charged once even though its locator stays
in the header as a guard for later splits. -/
theorem last_path {start : Word} (path : Path f back stop start vs)
    (inc : Seed.Contains f g) (ne : vs ≠ []) (ray : SymShortcut) (prev : Word) :
    ∃ v, Path f back stop (lastAt g back ray vs start prev) (v :: rest ray vs) := by
  induction path generalizing prev with
  | done => contradiction
  | @step i j row v vs diff lk pay pt tail ih =>
    rw [lastAt,rest]
    by_cases bit : strictlyAbove v ray = true
    · rw [ite_eq_left bit,ite_eq_left bit]
      by_cases empty : vs = []
      · subst vs
        exact ⟨v,.step diff lk pay pt tail⟩
      rw [field,inc _ _ lk]
      exact ih empty _
    rw [ite_eq_right bit,ite_eq_right bit]
    exact ⟨v,.step diff lk pay pt tail⟩

theorem code_runs {s : Splitter.Mem} (cur : s.reg 0 = .ptr z.addr)
    (ready : Ready s.heap z back ray p q l r w stop vs) (ne : vs ≠ []) :
    ∃ t k, Run (code back) s t k s.size ∧
      t.heap = change s.heap z back p q l r w stop (t.reg 3) ∧
      t.reg 0 = .ptr z.addr ∧ t.reg 2 = exit ray vs .nil ∧
      t.reg 3 = lastAt s.heap back ray vs (if back then r else l) .nil ∧
      sliceLen t.heap (back,updated z back) = (rest ray vs).length + 1 ∧
      (∀ d ∈ (boundary z back).line, ∀ row : TieBookWrapper.Row,
        sliceLen (change (s.heap.insert d.addr row) z back p q l r w stop (t.reg 3))
          (back,updated z back) = (rest ray vs).length + 1) ∧
      k + fee*(sliceLen t.heap (back,updated z back) - 1) ≤ fee*sliceLen s.heap (back,z) + 27 := by
  obtain ⟨f,inc,a,b,free,path⟩ := ready.chain
  obtain ⟨u,one,heap,ptr,bp,lw,stop',here,nil,go,init,zero⟩ := prepare_runs cur ready.site ready.bound
  have line : Color.Stored (u.extend (fun _ => .nil)) 4 ray := by
    obtain ⟨i,y,v,eq,st⟩ := ready.line
    exact ⟨i,y,v,by simp [lw,eq],show ShortcutRow u.heap i ray y v from heap.symm ▸ st⟩
  obtain ⟨v,k,two,⟨hp,save⟩,_,_,ans,last,paid⟩ :=
    loop_runs path (heap.symm ▸ inc) here line stop' nil go
  have same := hp.trans heap
  have p₀ := (save 0 (by decide) (by decide) (by decide) (by decide)).trans ptr
  have p₆ := (save 6 (by decide) (by decide) (by decide) (by decide)).trans bp
  obtain ⟨t,three,post,_,bit,tail,head⟩ := publish_runs p₀ p₆ (same.symm ▸ ready.site)
    (same.symm ▸ ready.bound) ready.apart
  rw [zero,heap] at last
  obtain ⟨vtx,out⟩ := last_path path inc ne ray .nil
  rw [← last] at out
  rw [same,← tail] at post
  have after_ := changed_length (z:=z) inc a b ready.apart out p q l r w
  rw [← tail,← post,List.length_cons] at after_
  have before := sliceLen_eq ready.site ready.bound (path_mono path inc)
  have su : u.size = s.size := congrArg (fun h : Heap => h.keys.card) heap
  have sv : v.size = s.size := congrArg (fun h : Heap => h.keys.card) same
  refine ⟨t,_,((lifted one).seq (two.seq (lifted three))).mono le_rfl (by omega),
    post,head.trans p₀,bit.trans (ans.trans (by rw [init])),tail.trans last,after_,?_,by rw [before,after_,Nat.add_sub_cancel];omega⟩

  intro d m row
  rw [tail,← List.length_cons (a:=vtx)]
  refine changed_length (z:=z) ?_ a b ready.apart out p q l r w
  intro i u lk
  have ne : i ≠ d.addr := fun eq => free d m (eq ▸ Finmap.mem_of_lookup_eq_some lk)
  exact (Finmap.lookup_insert_of_ne _ ne).trans (inc _ _ lk)

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase
