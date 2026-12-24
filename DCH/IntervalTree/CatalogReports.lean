module

public import DCH.IntervalTree.EndpointStream
public import DCH.Parametric.ChunkPatch
import Mathlib.Tactic

/-! Turn the physical chunk patch's exterior neighbors and born pieces
into complete geometric reports. The pass reads each born line a constant
number of times. No other block or unchanged exterior piece is scanned. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Outer.Catalog Cslib.Algorithms.Lean Set Envelope Sentinels
open scoped Classical

structure Payload where
  chunk : EnvelopeChunk
  arcs : List Arc

def describe (prev after_ : Option Point) : List (List Point) → TimeM ℕ (List Payload)
  | [] => ⟨[],1⟩
  | []::cs => let z := describe prev after_ cs; ⟨z.ret,z.time+1⟩
  | (p::ps)::cs =>
    let tail := (p::ps).getLastD p
    let next := (cs.head?.bind List.head?).or after_
    let arcs := arcStream prev next (p::ps)
    let rest := describe (some tail) after_ cs
    ⟨⟨⟨p::ps,lowerEnd tail next,upperEnd p prev⟩,arcs.ret⟩::rest.ret,
      arcs.time+rest.time+ps.length+8⟩

structure Payload.Good (r : Payload) (S : Finset Point) : Prop where
  shape : CorrectChunk S r.chunk
  lines : r.arcs.map Arc.point=r.chunk.lines
  arcs_ok : ∀ a ∈ r.arcs, r.chunk.lo≤a.lo ∧ a.lo<a.hi ∧ a.hi≤r.chunk.hi ∧
    ∀ x : ℝ, x ∈ Envelope.activity S a.point ↔ a.lo≤x ∧ (x : EReal)≤a.hi

private theorem flatHead (cs : List (List Point)) (nz : ∀ c ∈ cs, c≠[]) :
    cs.flatten.head?=cs.head?.bind List.head? := by
  cases cs with
  | nil => rfl
  | cons c cs => cases c with
    | nil => exact (nz _ List.mem_cons_self rfl).elim
    | cons => rfl

theorem describe_ok (pre post : List Point) (cs : List (List Point)) (S : Finset Point)
    (seq : UpperChain S=pre++cs.flatten++post) (nz : ∀ c ∈ cs, c≠[]) :
    let z := describe pre.getLast? post.head? cs
    z.ret.map (fun r => r.chunk.lines)=cs ∧ (∀ r ∈ z.ret, r.Good S) ∧ z.time ≤ 17*cs.flatten.length+1 := by
  induction cs generalizing pre with
  | nil => exact ⟨rfl,by simp [describe],le_rfl⟩
  | cons part cs ih =>
    cases part with
    | nil => exact (nz _ List.mem_cons_self rfl).elim
    | cons p ps =>
      let piece := p::ps
      let last := piece.getLastD p
      let next := (cs.head?.bind List.head?).or post.head?
      have restNon : ∀ c ∈ cs, c≠[] := fun c hc => nz c (List.mem_cons_of_mem _ hc)
      have append : (cs.flatten++post).head?= next := by rw [List.head?_append,flatHead cs restNon]
      have endpt : (pre++piece).getLast?=some last := by simp [piece,last,List.getLast?_append,List.getLast?_eq_some_getLast (List.cons_ne_nil p ps)]
      have cut : UpperChain S=pre++piece++(cs.flatten++post) := by simpa [piece,List.append_assoc] using seq
      have ⟨tail,correct,work⟩ := ih (pre++piece) (by simpa [piece,List.append_assoc] using seq) restNon
      rw [endpt] at tail correct work
      let arcs := (arcStream pre.getLast? next piece).ret
      let chunk : EnvelopeChunk := ⟨piece,lowerEnd last next,upperEnd p pre.getLast?⟩
      have content := arcStream_size pre.getLast? next piece
      have whole (x : ℝ) : (∃ a ∈ piece, x ∈ activity S a) ↔ chunk.lo≤x ∧ (x : EReal)≤chunk.hi := by
        have o := chunk_endpoints pre p ps (cs.flatten++post) (by simpa [piece,List.append_assoc] using cut) x
        simpa [chunk,last,piece,append] using o
      have active : p ∈ upperVertices S := mem_upperChain.mp (cut ▸ (by simp [piece]))
      obtain ⟨l,r,lt,exposed⟩ := upperVertex_exposed_interval active
      obtain ⟨y,ly,yr⟩ := exists_between lt
      obtain ⟨z,yz,zr⟩ := exists_between yr
      have interior (x : ℝ) (lx : l<x) (xr : x<r) : x ∈ activity S p := by
        intro q hq; by_cases eq : q=p
        · subst q; rfl
        · exact (exposed x ⟨lx,xr⟩ q hq eq).le
      have wide := ((whole y).mp ⟨p,List.mem_cons_self,interior _ ly yr⟩).1.trans_lt ((EReal.coe_lt_coe_iff.mpr yz).trans_le
        ((whole z).mp ⟨p,List.mem_cons_self,interior _ (ly.trans yz) zr⟩).2)
      have shape : CorrectChunk S chunk := ⟨wide,whole⟩
      have thisOne : (⟨chunk,arcs⟩ : Payload).Good S := by
        refine ⟨shape,content.1,?_⟩
        intro a ha
        have member : a ∈ (arcStream pre.getLast? (cs.flatten++post).head? piece).ret := append ▸ ha
        have ⟨aw,_,eq⟩ := arcStream_geometry pre piece (cs.flatten++post) cut a member
        have ⟨al,ar⟩ := arc_in_chunk pre piece (cs.flatten++post) cut a member chunk shape rfl
        exact ⟨al,aw,ar,eq⟩
      refine ⟨congrArg (piece::·) tail,fun r hr => (List.mem_cons.mp hr).elim (fun eq => eq ▸ thisOne) (correct r),?_⟩
      have measured := content.2
      change (arcStream pre.getLast? next piece).time+(describe (some last) post.head? cs).time+ps.length+8 ≤ _
      simp only [List.flatten_cons,List.length_append,List.length_cons]
      change (arcStream pre.getLast? next piece).time=8*(ps.length+1)+1 at measured
      omega

theorem Payload.agrees {S : Finset Point} {a b : EnvelopeChunk} (ha : CorrectChunk S a) (hb : CorrectChunk S b) (same : a.lines=b.lines) :
    a.lo=b.lo ∧ a.hi=b.hi := by
  have le {p q : EnvelopeChunk} (one : CorrectChunk S p) (two : CorrectChunk S q) (eq : p.lines=q.lines) :
      q.lo≤p.lo ∧ p.hi≤q.hi := by
    let node : BTree.Addressed.Site := ⟨0,0,encode q.lo,encode q.hi⟩
    let bounds : Range := ⟨p.lo,p.hi,one.1.le⟩
    have cover := (fits_iff node bounds one.1).mpr (by
      intro x inside
      have hit := (one.2 x).mpr inside; rw [eq] at hit
      have span := (two.2 x).mp hit; exact ⟨strict.monotone span.1,strict.monotone span.2⟩)
    exact ⟨strict.le_iff_le.mp cover.1,strict.le_iff_le.mp cover.2⟩
  have x := le ha hb same; have y := le hb ha same.symm
  exact ⟨le_antisymm y.1 x.1,le_antisymm x.2 y.2⟩

theorem Payload.piece {S h} (part : Maintained.Partition S h) (r : Payload) (valid : r.Good S) (raw : r.chunk.lines ∈ part.chunks) :
    r.chunk.asChunk ∈ Maintained.pieces part.chunks := by
  have line := (Maintained.labeled part).1
  rw [←line] at raw; obtain ⟨z,seen,same⟩ := List.mem_map.mp raw
  have ⟨lo,hi⟩ := Payload.agrees ((Maintained.labeled part).2 z seen).1 valid.shape same
  have eq : z.asChunk=r.chunk.asChunk := by simp [EnvelopeChunk.asChunk,lo,hi,same]
  exact List.mem_reverse.mpr (eq ▸ List.mem_map_of_mem seen)

def patchPayloads (patch : Outer.Catalog.Patch) : TimeM ℕ (List Payload) :=
  let z := describe patch.left patch.right (patch.born.map Outer.Catalog.Piece.points)
  ⟨z.ret,z.time+patch.born.length⟩

theorem patchPayloads_ok (tree : Outer.Catalog.Tree) (S : Finset Point) (h base : ℕ) (pos : 0<h)
    (rep : Outer.Catalog.Represents tree S h) (p : Point) (seen : p ∈ UpperChain S) (fresh : List Point)
    (exposed : fresh=JoinDelete.newlyVisible S (S.erase p)) :
    let patch := (Outer.Catalog.update tree base h p fresh).ret
    let part : Maintained.Partition (S.erase p) h := ⟨Outer.Catalog.content patch.tree,(Outer.Catalog.update_ok tree S h base pos rep p seen fresh exposed).1.1,
      (Outer.Catalog.update_ok tree S h base pos rep p seen fresh exposed).1.2⟩
    let z := patchPayloads patch
    (∀ r ∈ z.ret, r.Good (S.erase p) ∧ r.chunk.asChunk ∈ Maintained.pieces part.chunks) ∧
       z.time ≤ 17*(patch.born.flatMap Outer.Catalog.Piece.points).length+1+patch.born.length := by
  let patch := (Outer.Catalog.update tree base h p fresh).ret
  obtain ⟨after_,⟨L,R,_,newSeq,left,right⟩,_⟩ := Outer.Catalog.update_ok tree S h base pos rep p seen fresh exposed
  let part : Maintained.Partition (S.erase p) h := ⟨_,after_.1,after_.2⟩
  change Kinetic.ChainTree.sequence patch.tree=L++patch.born++R at newSeq
  have seq : UpperChain (S.erase p)=(L.flatMap Piece.points)++(patch.born.map Piece.points).flatten++R.flatMap Piece.points := by
    have eq := after_.1; unfold content at eq
    change (Kinetic.ChainTree.sequence patch.tree).flatMap Piece.points=_ at eq
    simpa [newSeq,List.flatMap_append,List.flatMap_def] using eq.symm
  have incl (c) (hc : c ∈ patch.born.map Piece.points) : c ∈ part.chunks := by
    change c ∈ (Kinetic.ChainTree.sequence patch.tree).map Piece.points
    obtain ⟨piece,hm,rfl⟩ := List.mem_map.mp hc
    exact List.mem_map_of_mem (newSeq ▸ List.mem_append_left _ (List.mem_append_right _ hm))
  have ⟨aligned,valid,price⟩ := describe_ok (L.flatMap Piece.points) (R.flatMap Piece.points) _ (S.erase p) seq
    (fun c hc => List.ne_nil_of_length_pos ((part.packed _ (incl c hc)).1))
  change patch.left=_ at left; change patch.right=_ at right; rw [←left,←right] at aligned valid price
  refine ⟨fun r hr => ⟨valid r hr,Payload.piece part r (valid r hr) (incl _ (aligned ▸ List.mem_map_of_mem hr))⟩,?_⟩
  exact Nat.add_le_add_right price _

end DCH.IntervalTree.Maintenance
