module

public import DCH.Merger.Machine.BridgeBucketBatch

/-! Park both incident event lists before replacing a public hull vertex.
The detached heads retain the old lists, which certificate repair can
classify into retired and surviving events. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

theorem same_chain {idx : Index} {xs ys : List ℕ} (head : nextAt xs .nil = nextAt ys .nil)
    (lhs : Follows idx xs) (rhs : Follows idx ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [nextAt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [nextAt] at head
    | cons y ys =>
      have eq : x=y := by simpa [nextAt] using head
      subst y
      exact congrArg (x :: ·) (ih (lhs.1.symm.trans rhs.1) lhs.2 rhs.2)

def clearRoot {α : Type} [EmptyCollection α] (values : ℕ → α) (a : ℕ) := Function.update values a ∅

def cleared (idx : Index) (a : ℕ) := Function.update idx a .nil

theorem represents_cleared {h idx owners rows} (rep : Represents h idx owners rows) {a : ℕ} (ma : a ∈ owners) :
    Represents h (cleared idx a) owners (clearRoot rows a) := by
  have sub (b) : clearRoot rows a b ⊆ rows b := by
    by_cases eq : b=a <;> simp [eq,clearRoot,Function.update_of_ne]
  refine ⟨rep.roots,fun b hb i hi => rep.issued _ hb _ (sub _ hi),
    fun b hb c hc i ji jj => rep.unique _ hb _ hc _ (sub _ ji) (sub _ jj),?_⟩
  intro b hb
  by_cases eq : b=a
  · subst b
    exact ⟨[],by simp [cleared,Follows,nextAt],.nil,by simp [clearRoot]⟩
  · obtain ⟨xs,chain,nd,eqs⟩ := rep.lists b hb
    refine ⟨xs,chain.copy ?_,nd,by simpa [clearRoot,Function.update_of_ne eq] using eqs⟩
    intro j hj
    apply Function.update_of_ne
    rcases List.mem_cons.mp hj with rfl | mem
    · exact eq
    · exact fun e => (rep.issued b hb j (eqs ▸ List.mem_toFinset.mpr mem)).2 (e ▸ ma)

def park (root dst : Reg) : WideCode := .seq (load root 9 dst) (.atom (.write root 9 5))
def parkBoth : WideCode := .seq (park 0 40) (.branch (.equal 3 5) (assign (.clear 41)) (park 3 41))

private theorem park_exec (base dst : Reg) (nr : base ≠ dst) (nn : (5 : Reg) ≠ dst)
    {h idx a} (s : WideMem) (hp : s.heap=place h idx) (ptr : s.reg base = .ptr a) (live : a ∈ h.keys) (null : s.reg 5=.nil) :
    (park base dst).exec s = some {s.put dst (idx a) with heap := place h (cleared idx a)} := by
  let u := s.put dst (idx a)
  have rd : (load base 9 dst : WideCode).exec s = some u := readIndex hp ptr live
  have put := writeIndex (s := u) (src := 5) hp ((Function.update_of_ne nr ..).trans ptr) live
  have un : u.reg 5 = .nil := (Function.update_of_ne nn ..).trans null
  unfold park
  rw [Script.exec,rd,Option.bind_some]
  simpa only [cleared,un] using put

def restIndex (idx : Index) (a : ℕ) (b : Option ℕ) :=
  b.elim (cleared idx a) (cleared (cleared idx a))
def restRows (rows : ℕ → Finset ℕ) (a : ℕ) (b : Option ℕ) :=
  b.elim (clearRoot rows a) (clearRoot (clearRoot rows a))

/-- Empty the bucket on the removed vertex and, if present, on its saved
successor. Read both old heads into registers before their owners retire.
Every old event's index word is available for subsequent traversal. -/
theorem park_roots {h idx owners rows} (rep : Represents h idx owners rows) {a : ℕ} {b : Option ℕ}
    (ma : a ∈ owners) (mb : ∀ j ∈ b, j ∈ owners ∧ j ≠ a)
    (s : WideMem) (hp : s.heap=place h idx) (ptr : s.reg 0=.ptr a) (right : s.reg 3=(b.map Word.ptr).getD .nil)
    (null : s.reg 5=.nil) :
    ∃ t, (parkBoth.code 5).Runs s t 8 s.size ∧ t.heap=place h (restIndex idx a b) ∧
      t.reg 40=idx a ∧ t.reg 41=b.elim .nil idx ∧ Represents h (restIndex idx a b) owners (restRows rows a b) ∧
      (∀ i ∉ owners, restIndex idx a b i=idx i) ∧ ∀ k : Reg, k ≠ 40 → k ≠ 41 → t.reg k=s.reg k := by
  let u : WideMem := {s.put 40 (idx a) with heap := place h (cleared idx a)}
  have step : (park 0 40).exec s = some u := park_exec 0 40 (by decide) (by decide) s hp ptr (rep.roots _ ma) null
  have onRight : u.reg 3=(b.map Word.ptr).getD .nil := right
  have un : u.reg 5=.nil := null
  cases b with
  | none =>
    let t := u.put 41 .nil
    have exec : parkBoth.exec s=some t := by
      simp [parkBoth,Script.exec,step,Comparison.target,onRight,un,assign,Atom.exec,Assignment.eval,t]
    exact ⟨t,(Script.sound _ 5 exec).1,rfl,rfl,rfl,represents_cleared rep ma,
      fun i miss => Function.update_of_ne (fun (e : i = a) => miss (e.symm ▸ ma)) ..,
      fun k p q => (Function.update_of_ne q ..).trans (Function.update_of_ne p ..)⟩
  | some j =>
    obtain ⟨mj,ne⟩ := mb j rfl
    let ix := cleared idx a
    let t : WideMem := {u.put 41 (ix j) with heap := place h (cleared ix j)}
    have put : (park 3 41).exec u=some t := park_exec 3 41 (by decide) (by decide) u rfl onRight (rep.roots _ mj) un
    have exec : parkBoth.exec s=some t := by
      unfold parkBoth
      rw [Script.exec,step,Option.bind_some,Script.exec]
      simp only [Comparison.target,onRight,un,Option.map_some,Option.getD_some,reduceCtorEq,decide_false,Option.bind_some,ite_false]
      exact put
    exact ⟨t,(Script.sound _ 5 exec).1,rfl,rfl,Function.update_of_ne ne ..,
      represents_cleared (represents_cleared rep ma) mj,
      fun i miss => (Function.update_of_ne (fun (e : i = j) => miss (e.symm ▸ mj)) ..).trans (Function.update_of_ne (fun (e : i = a) => miss (e.symm ▸ ma)) ..),
      fun k p q => (Function.update_of_ne q ..).trans (Function.update_of_ne p ..)⟩

theorem row_private {h idx owners rows} (rep : Represents h idx owners rows) {a : ℕ}
    (root : a ∈ owners) {xs : List ℕ} (head : idx a=nextAt xs .nil) (chain : Follows idx xs) {i} (mem : i ∈ xs) :
    i ∉ owners := by
  obtain ⟨ys,linked,_,members⟩ := rep.lists a root
  have eq := same_chain (head.symm.trans linked.1) chain linked.2
  exact (rep.issued _ root _ (members ▸ List.mem_toFinset.mpr (eq ▸ mem))).2

/-- The deletion produces exactly the old incident event addresses,
physically decouples them from the source handles, and leaves their
lists available even if the removed public handle is subsequently freed. -/
theorem park_incident {I : Inputs} {h : Storage} {out : List ℕ} (tab : CreationTables I h out)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (base : ∀ p ∈ I.visible, ∃ i, read h (tab.routing.loc p) 0 = some (.ptr i))
    {p pre post} (cut : I.visible = pre ++ p :: post) (s : WideMem)
    (hp : s.heap = place h (extendIndex (fun _ => .nil) (endpoint tab) (streamRows tab)))
    (cur : s.reg 0 = .ptr (tab.routing.loc p)) (right : s.reg 3 = Publish.encode tab.routing.loc post.head?)
    (null : s.reg 5=.nil) :
    let a := tab.routing.loc p
    let b := post.head?.map tab.routing.loc
    let idx := extendIndex (fun _ => .nil) (endpoint tab) (streamRows tab)
    let idx' := restIndex idx a b
    ∃ t xs ys, (parkBoth.code 5).Runs s t 8 s.size ∧ t.heap=place h idx' ∧
      Represents h idx' (handles tab) (restRows (bucketRows tab) a b) ∧
      t.reg 40=nextAt xs .nil ∧ t.reg 41=nextAt ys .nil ∧
      Follows idx' xs ∧ Follows idx' ys ∧ xs.length+ys.length ≤ 6 ∧
      ∀ z, z ∈ incident I p ↔ ∃ i ∈ xs ++ ys, (i,z) ∈ streamRows tab := by
  let a := tab.routing.loc p
  let b := post.head?.map tab.routing.loc
  let idx := extendIndex (fun _ => .nil) (endpoint tab) (streamRows tab)
  let idx' := restIndex idx a b
  have vis : p ∈ I.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  have succVis {q} (mem : q ∈ post.head?) : q ∈ I.visible :=
    cut ▸ List.mem_append_right _ (.tail _ (List.mem_of_mem_head? mem))
  have root : a ∈ handles tab := List.mem_toFinset.mpr (List.mem_map_of_mem vis)
  have owners {q} (mem : q ∈ post.head?) : tab.routing.loc q ∈ handles tab :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (succVis mem))
  have sep (j) (mem : j ∈ b) : j ∈ handles tab ∧ j ≠ a := by
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp mem
    refine ⟨owners hq,?_⟩
    intro eq
    have same := tab.routing.injective (mem_upperChain.mp (succVis hq)) (mem_upperChain.mp vis) eq
    have ord := upperChain_increasing I.points
    change I.visible.Pairwise _ at ord
    rw [cut,List.pairwise_append] at ord
    exact ((List.pairwise_cons.mp ord.2.1).1 q (List.mem_of_mem_head? hq)).ne (congrArg Prod.fst same.symm)
  have rep := represented_tables tab ok gp ex base
  have port : s.reg 3=(b.map Word.ptr).getD .nil := by cases eq : post.head? <;> simpa [Publish.encode,b,eq] using right
  obtain ⟨t,run,heap,first,second,valid,keep,_⟩ := park_roots rep root sep s hp cur port null
  obtain ⟨xs,ys,xHead,xChain,yHead,yChain,empty,bound,cover⟩ := indexed_incident tab ok gp ex base cut
  refine ⟨t,xs,ys,run,heap,valid,first.trans xHead,?_,xChain.copy (fun i m => keep i (row_private rep root xHead xChain m)),?_,bound,cover⟩
  · cases e : post.head? with
    | none => simpa [b,e,empty e,nextAt] using second
    | some q =>
      have y : idx (tab.routing.loc q) = nextAt ys .nil := yHead q e
      have rightHead : b.elim .nil idx = idx (tab.routing.loc q) := by simp [b,e]
      exact second.trans (rightHead.trans y)
  · apply yChain.copy
    intro i m
    apply keep
    cases e : post.head? with
    | none => simp [empty e] at m
    | some q => exact row_private rep (owners e) (yHead q e) yChain m

end DCH.Merger.Physical.BridgeCode.EventIndex
