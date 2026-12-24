module

public import DCH.Queries.Machine.SecondaryCall
public import DCH.Incremental.Seek
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! A searchable bounded-record image of the incremental upper chain.
Each terminal stores the best vertex along its search prefix. At an exact
edge time the machine selects the line active immediately to the right. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental.VerticalMachine
open PointerMachine IntervalTree BTree BTree.Addressed.DirectoryMachine
open Merger Merger.Physical.BridgeCode Primal.Physical Kinetic Envelope
open IntervalTree.Sentinels.Symbolic.RecordKeys.QueryPageMachine (fresh insert_fresh)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

def edgeRatio (p q : Point) : Ratio :=
  if pos : p.1<q.1 then .contact p q pos
  else if neg : q.1<p.1 then .contact q p neg
  else .scalar 0

theorem edge_value (p q : Point) : (edgeRatio p q).value=edgeSlope p q := by
  unfold edgeRatio
  split
  · rfl
  split
  · simp only [Ratio.contact,Ratio.value,edgeSlope]; rw [← neg_sub q.2 p.2, ← neg_sub q.1 p.1, neg_div_neg_eq]
  · have eq : q.1=p.1 := by linarith
    simp [edgeSlope,eq,Ratio.scalar,Ratio.value]

def payload : Option Point → Fin 4 → Word
  | none => fun _ => .nil
  | some p => row (.scalar 0) (.scalar p.1) (.scalar p.2) .nil

structure Image where
  heap : Heap 4
  root : ℕ
  dir : Directory ℕ

def leaf (h : Heap 4) (best : Option Point) : Image :=
  let a := fresh h
  let u := h.insert a (payload best)
  let header := row .nil .nil (.ptr a) .nil
  ⟨u.insert (fresh u) header,fresh u,.tip ⟨a,0,0⟩⟩

def fork (l r : Image) (cut : Ratio) : Image :=
  let cell := row (.scalar cut.num) (.scalar cut.den) (.ptr l.root) (.ptr r.root)
  ⟨r.heap.insert (fresh r.heap) cell,fresh r.heap,.fork 0 0 (Sentinels.finite cut.value) l.dir r.dir⟩

/-- The directory's strict-less branch corresponds to a successful expiry
test. A vertex without a predecessor passes every finite probe. -/
def image (h : Heap 4) (best : Option Point) : Incremental.Tree → Image
  | .nil => leaf h best
  | .node _ l v r =>
    let yes := image h (some v.point) r
    match v.prev with
    | none => yes
    | some p => fork yes (image yes.heap best l) (edgeRatio p v.point)

def answer (t : Incremental.Tree) (x : ℝ) (best : Option Point) :=
  ((boundary true (fun v => decide ((x : WithTop ℝ)<expiry v)) t).1.map Neighbors.point).or best

structure Represents (z : Image) (t : Incremental.Tree) (best : Option Point) : Prop where
  stored : Stored Child.data z.heap z.dir z.root
  height : z.dir.page.height ≤ t.depth
  returns : ∀ x : ℝ, z.heap.lookup (selectChild (↑x) z.dir).ret.data=some (payload (answer t x best))

theorem image_spec (h : Heap 4) (best : Option Point) (t : Incremental.Tree) :
    let z := image h best t
    Represents z t best ∧ (∀ i v, h.lookup i=some v → z.heap.lookup i=some v) ∧
      z.heap.keys.card ≤ h.keys.card + 3*t.size+2 := by
  induction t generalizing h best with
  | nil =>
    let u := h.insert (fresh h) (payload best)
    obtain ⟨keepU,sizeU⟩ := insert_fresh h (payload best)
    obtain ⟨keep,size⟩ := insert_fresh u (row .nil .nil (.ptr (fresh h)) .nil)
    refine ⟨⟨.tip (Finmap.lookup_insert _),by exact Nat.zero_le _,fun x => ?_⟩,
      fun i v hv => keep i v (keepU i v hv),?_⟩
    · exact keep _ _ (Finmap.lookup_insert _)
    · change (u.insert _ _).keys.card ≤ _
      rw [size]
      change u.keys.card=h.keys.card+1 at sizeU
      simp [RBTree.RBNode.size,sizeU]
  | node color l v r il ir =>
    let yes := image h (some v.point) r
    obtain ⟨okY,presY,sizeY⟩ := ir h (some v.point)
    have yesAnswer (x : ℝ) (hit : (x : WithTop ℝ)<expiry v) :
        answer (.node color l v r) x best = answer r x (some v.point) := by
      simp [answer,boundary,hit]
    have noAnswer (x : ℝ) (miss : ¬(x : WithTop ℝ)<expiry v) :
        answer (.node color l v r) x best = answer l x best := by simp [answer,boundary,miss]
    cases prev : v.prev with
    | none =>
      simp only [image,prev]
      refine ⟨⟨okY.stored,okY.height.trans ?_,fun x => ?_⟩,presY,?_⟩
      · simp [RBTree.RBNode.depth]; omega
      · rw [yesAnswer _ (by simp [expiry,prev])]; exact okY.returns x
      · simp only [RBTree.RBNode.size]; omega
    | some p =>
      let no := image yes.heap best l
      let cut := edgeRatio p v.point
      obtain ⟨okN,presN,sizeN⟩ := il yes.heap best
      let words := row (.scalar cut.num) (.scalar cut.den) (.ptr yes.root) (.ptr no.root)
      obtain ⟨kept,size⟩ := insert_fresh no.heap words
      simp only [image,prev]
      change Represents (fork yes no cut) _ _ ∧ _ ∧ _
      refine ⟨⟨.fork cut (by simp) (Finmap.lookup_insert _) ((okY.stored.mono presN).mono kept)
        (okN.stored.mono kept),?_,?_⟩,fun i a hv => kept _ _ (presN _ _ (presY i a hv)),?_⟩
      · have hr : yes.dir.page.height ≤ r.depth := okY.height
        have hl : no.dir.page.height ≤ l.depth := okN.height
        simp only [fork,Directory.page,Page.height,RBTree.RBNode.depth]; omega
      · intro x
        by_cases hit : (x : WithTop ℝ)<expiry v
        · rw [yesAnswer _ hit]
          have lt : x<cut.value := by simpa [cut,edge_value,expiry,prev] using hit
          have eq : (selectChild (↑x) (fork yes no cut).dir).ret = (selectChild (↑x) yes.dir).ret := by
            simp [fork,selectChild,BTree.Addressed.branch,lt]
          rw [eq]; exact kept _ _ (presN _ _ (okY.returns x))
        · rw [noAnswer _ hit]
          have lt : ¬ x<cut.value := by simpa [cut,edge_value,expiry,prev] using hit
          have eq : (selectChild (↑x) (fork yes no cut).dir).ret = (selectChild (↑x) no.dir).ret := by
            simp [fork,selectChild,BTree.Addressed.branch,lt]
          rw [eq]; exact kept _ _ (okN.returns x)
      · change (no.heap.insert _ _).keys.card ≤ _
        rw [size]
        change no.heap.keys.card ≤ yes.heap.keys.card+3*l.size+2 at sizeN
        change yes.heap.keys.card ≤ h.keys.card+3*r.size+2 at sizeY
        simp only [RBTree.RBNode.size]; omega

/-- Field one of the resident header points to its local vertical index.
Field zero remains available to the outer hierarchy's routing page. -/
def At (h : Heap 4) (i : ℕ) (S : Finset Point) := ∃ t root dir header,
  Incremental.Rep t S ∧ h.lookup i=some header ∧ header 1=.ptr root ∧
  Represents ⟨h,root,dir⟩ t none

theorem At.mono {h h' : Heap 4} {i S} (v : At h i S)
    (pres : ∀ j r, h.lookup j=some r → h'.lookup j=some r) : At h' i S := by
  obtain ⟨t,p,d,hdr,ok,rd,ptr,rep⟩ := v
  exact ⟨t,p,d,hdr,ok,pres _ _ rd,ptr,rep.stored.mono pres,rep.height,fun x => pres _ _ (rep.returns x)⟩

/-- A concrete initial image for a represented functional chain, including
its header and empty terminal. This theorem counts stored rows. -/
theorem snapshot (h : Heap 4) (header : Fin 4 → Word) {t S} (rep : Incremental.Rep t S) :
    ∃ (out : Heap 4) (i : ℕ), At out i S ∧ (∀ j v, h.lookup j=some v → out.lookup j=some v) ∧
      (∃ r, out.lookup i=some r ∧ ∀ f≠1,r f=header f) ∧ out.keys.card≤h.keys.card+3*(1+S.card) := by
  let z := image h none t
  let hdr := Function.update header 1 (.ptr z.root)
  let out := z.heap.insert (fresh z.heap) hdr
  obtain ⟨ok,kept,sz⟩ := image_spec h none t
  obtain ⟨keep,card⟩ := insert_fresh z.heap hdr
  have sub := rep.size_le
  change z.heap.keys.card ≤ _ at sz
  refine ⟨out,fresh z.heap,⟨t,z.root,z.dir,hdr,rep,Finmap.lookup_insert _,by simp [hdr],
    ok.stored.mono keep,ok.height,fun x => keep _ _ (ok.returns x)⟩,
    fun j v hv => keep j v (kept j v hv),⟨hdr,Finmap.lookup_insert _,fun _ ne => Function.update_of_ne ne ..⟩,?_⟩
  change out.keys.card = _ at card
  omega

def loadRoot : Script 6 4 := ops [.read 0 1 0,.assignment (.clear 3)]
def readReply : Script 6 4 := ops [.read 0 1 1,.read 0 2 2,.read 0 0 0]

def query : Routine 6 4 :=
  .seq 0 (loadRoot.code 0) (.seq 0 program (readReply.code 0))

private theorem geometric {t S} (rep : Incremental.Rep t S) (x : ℝ) :
    DirectionalAnswer S x (answer t x none) := by
  obtain ⟨ok,_⟩ := seek_correct rep x
  have returned : (seek t x).ret.map Prod.fst=answer t x none := by
    simp [seek,answer,Option.map_map,Function.comp_def]
  rw [←returned]
  cases v : (seek t x).ret with
  | none => exact ok.vacant.mp v
  | some a =>
    obtain ⟨b,rfl⟩ := ok.answer _ v
    exact ⟨b.stored,b.rightActive⟩

theorem query_runs {s : Store 6 4} {i S} (h : At s.heap i S) (q : Ratio)
    (ptr : s.reg 0=.ptr i) (num : s.reg 1=.scalar q.num) (den : s.reg 2=.scalar q.den) :
    ∃ u a, query.Runs s u (24*logBudget S.card+20) s.size ∧ u.heap=s.heap ∧
      VerticalFold.SmallReply (K:=3) u a ∧ DirectionalAnswer S q.value a := by
  obtain ⟨t,p,d,hdr,rep,rd,root,im⟩ := h
  let v := (s.put 0 (.ptr p)).put 3 .nil
  have entry : loadRoot.exec s=some v := by
    simp [loadRoot,ops,Script.exec,Atom.exec,Assignment.eval,ptr,rd,root,v]
  have stored : Stored Child.data v.heap d p := im.stored
  obtain ⟨b,walk,same,leafPtr,_⟩ := lookup_runs stored (some q) rfl ⟨rfl,num,den⟩
  let a := answer t q.value none
  have reply : b.heap.lookup (selectChild (probeValue (some q)) d).ret.data=some (payload a) :=
    same ▸ im.returns q.value
  let row_ := payload a
  let u := ((b.put 1 (row_ 1)).put 2 (row_ 2)).put 0 (row_ 0)
  have ev : readReply.exec b=some u := by
    simp [readReply,ops,Script.exec,Atom.exec,Store.put,Function.update,leafPtr,reply,row_,u]
  have result : VerticalFold.SmallReply (K:=3) u a := by
    cases ha : a <;> simp [VerticalFold.SmallReply,VerticalFold.smallPort,u,row_,ha,payload,row,Store.put,Function.update]
  have bounded := select_height (probeValue (some q)) d
  have height : d.page.height ≤ t.depth := im.height
  have depth := rep.depth_le
  have lg := Nat.log_le_clog 2 (S.card+1)
  rw [←Nat.log2_eq_log_two] at lg
  have sizeB : b.size=s.size := congrArg (fun h => h.keys.card) same
  refine ⟨u,a,(Routine.seq_runs 0 (loadRoot.sound 0 entry).1 (Routine.seq_runs 0 walk (readReply.sound 0 ev).1)).mono ?_ ?_,
    same,result,geometric rep q.value⟩
  · change 4+1+(8*(selectChild _ d).time+1+6) ≤ 24*(1+Nat.clog 2 (S.card+1))+20
    omega
  · change max s.size (max s.size b.size) ≤ s.size
    simp [sizeB]

/-- Plug the six-register query directly into the physical hierarchy fold.
The cost uses the number of represented inputs at each resident. -/
theorem secondary {base : Heap 4} {domain resident} (atNode : ∀ i, domain i → At base i (resident i)) :
    VerticalFold.Secondary (RegisterMap.program query (VerticalFold.secondaryLayout 3)) domain resident base
      (fun i => 24*logBudget (resident i).card+20) 0 := by
  apply VerticalFold.install_secondary
  intro s i n d valid positive kept ptr num den
  obtain ⟨u,a,run,heap,reply,ok⟩ := query_runs ((atNode i valid).mono kept) ⟨n,d,positive⟩ ptr num den
  exact ⟨u,a,run,heap,reply,ok⟩

end DCH.Incremental.VerticalMachine
