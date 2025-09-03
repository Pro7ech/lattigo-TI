package ring

import "github.com/tuneinsight/lattigo/v6/utils/structs"

// DivFloorByLastModulusNTT divides (floored) the polynomial by its last modulus.
// The input must be in the NTT domain.
// Output poly level must be equal or one less than input level.
func (r RNSRing) DivFloorByLastModulusNTT(p0 RNSPoly, pool structs.BufferPool[*[]uint64], p1 RNSPoly) {

	level := r.Level()

	buff := RNSPoly{}
	buff.FromUintPool(pool, 2)
	defer buff.Recycle(pool)

	r[level].INTTLazy(p0.At(level), buff.At(0))

	RescaleConstants := r.RescaleConstants()

	for i, s := range r[:level] {
		s.NTTLazy(buff.At(0), buff.At(1))
		// (-x[i] + x[-1]) * -InvQ
		s.SubThenMulScalarMontgomeryTwoModulus(buff.At(1), p0.At(i), RescaleConstants[i], p1.At(i))
	}
}

// DivFloorByLastModulus divides (floored) the polynomial by its last modulus.
// Output poly level must be equal or one less than input level.
func (r RNSRing) DivFloorByLastModulus(p0, p1 RNSPoly) {

	level := r.Level()

	RescaleConstants := r.RescaleConstants()

	for i, s := range r[:level] {
		s.SubThenMulScalarMontgomeryTwoModulus(p0.At(level), p0.At(i), RescaleConstants[i], p1.At(i))
	}
}

// DivFloorByLastModulusManyNTT divides (floored) sequentially nbRescales times the polynomial by its last modulus. Input must be in the NTT domain.
// Output poly level must be equal or nbRescales less than input level.
func (r RNSRing) DivFloorByLastModulusManyNTT(nbRescales int, p0 RNSPoly, pool structs.BufferPool[*[]uint64], p1 RNSPoly) {

	if nbRescales == 0 {

		if !p0.Equal(&p1) {
			p1.Copy(&p0)
		}

	} else {

		rCpy := r.AtLevel(r.Level())

		buff := RNSPoly{}
		buff.FromUintPool(pool, r.Level())
		defer buff.Recycle(pool)

		rCpy.INTT(p0, buff)

		for i := 0; i < nbRescales; i++ {
			rCpy.DivFloorByLastModulus(buff, buff)
			rCpy = rCpy.AtLevel(rCpy.Level() - 1)
		}

		rCpy.NTT(buff, p1)
	}
}

// DivFloorByLastModulusMany divides (floored) sequentially nbRescales times the polynomial by its last modulus.
// Output poly level must be equal or nbRescales less than input level.
func (r RNSRing) DivFloorByLastModulusMany(nbRescales int, p0 RNSPoly, pool structs.BufferPool[*[]uint64], p1 RNSPoly) {

	if nbRescales == 0 {

		if !p0.Equal(&p1) {
			p1.Copy(&p0)
		}

	} else {

		if nbRescales > 1 {

			rCpy := r.AtLevel(r.Level())

			buff := RNSPoly{}
			buff.FromUintPool(pool, r.Level())
			defer buff.Recycle(pool)

			rCpy.DivFloorByLastModulus(p0, buff)
			rCpy = rCpy.AtLevel(rCpy.Level() - 1)

			for i := 1; i < nbRescales; i++ {

				if i == nbRescales-1 {
					rCpy.DivFloorByLastModulus(buff, p1)
				} else {
					rCpy.DivFloorByLastModulus(buff, buff)
				}

				rCpy = rCpy.AtLevel(rCpy.Level() - 1)
			}

		} else {
			r.DivFloorByLastModulus(p0, p1)
		}
	}
}

// DivRoundByLastModulusNTT divides (rounded) the polynomial by its last modulus. The input must be in the NTT domain.
// Output poly level must be equal or one less than input level.
func (r RNSRing) DivRoundByLastModulusNTT(p0 RNSPoly, pool structs.BufferPool[*[]uint64], p1 RNSPoly) {

	level := r.Level()

	buff := new(RNSPoly)
	buff.FromUintPool(pool, 2)
	defer buff.Recycle(pool)

	r[level].INTTLazy(p0.At(level), buff.At(0))

	// Center by (p-1)/2
	pHalf := (r[level].Modulus - 1) >> 1

	r[level].AddScalar(buff.At(level), pHalf, buff.At(0))

	RescaleConstants := r.RescaleConstants()

	for i, s := range r[:level] {
		s.AddScalarLazy(buff.At(0), s.Modulus-BRedAdd(pHalf, s.Modulus, s.BRedConstant), buff.At(1))
		s.NTTLazy(buff.At(1), buff.At(1))
		s.SubThenMulScalarMontgomeryTwoModulus(buff.At(1), p0.At(i), RescaleConstants[i], p1.At(i))
	}
}

// DivRoundByLastModulus divides (rounded) the polynomial by its last modulus. The input must be in the NTT domain.
// Output poly level must be equal or one less than input level.
func (r RNSRing) DivRoundByLastModulus(p0 RNSPoly, pool structs.BufferPool[*[]uint64], p1 RNSPoly) {

	level := r.Level()

	buff := new(RNSPoly)
	buff.FromUintPool(pool, 2)
	defer buff.Recycle(pool)

	// Center by (p-1)/2
	pHalf := (r[level].Modulus - 1) >> 1

	r[level].AddScalar(p0.At(level), pHalf, buff.At(0))

	RescaleConstants := r.RescaleConstants()

	for i, s := range r[:level] {
		s.AddScalarLazyThenNegTwoModulusLazy(p0.At(i), s.Modulus-BRedAdd(pHalf, s.Modulus, s.BRedConstant), buff.At(1))
		s.AddLazyThenMulScalarMontgomery(buff.At(0), buff.At(1), RescaleConstants[i], p1.At(i))
	}
}

// DivRoundByLastModulusManyNTT divides (rounded) sequentially nbRescales times the polynomial by its last modulus. The input must be in the NTT domain.
// Output poly level must be equal or nbRescales less than input level.
func (r RNSRing) DivRoundByLastModulusManyNTT(nbRescales int, p0 RNSPoly, pool structs.BufferPool[*[]uint64], p1 RNSPoly) {

	if nbRescales == 0 {

		if !p0.Equal(&p1) {
			p1.Copy(&p0)
		}

	} else {

		if nbRescales > 1 {

			rCpy := r.AtLevel(r.Level())

			buff := RNSPoly{}
			buff.FromUintPool(pool, r.Level())
			defer buff.Recycle(pool)

			rCpy.INTT(p0, buff)
			for i := 0; i < nbRescales; i++ {
				rCpy.DivRoundByLastModulus(buff, pool, buff)
				rCpy = rCpy.AtLevel(rCpy.Level() - 1)
			}

			rCpy.NTT(buff, p1)

		} else {
			r.DivRoundByLastModulusNTT(p0, pool, p1)
		}
	}
}

// DivRoundByLastModulusMany divides (rounded) sequentially nbRescales times the polynomial by its last modulus.
// Output poly level must be equal or nbRescales less than input level.
func (r RNSRing) DivRoundByLastModulusMany(nbRescales int, p0 RNSPoly, pool structs.BufferPool[*[]uint64], p1 RNSPoly) {

	if nbRescales == 0 {

		if !p0.Equal(&p1) {
			p1.Copy(&p0)
		}

	} else {

		if nbRescales > 1 {

			rCpy := r.AtLevel(r.Level())

			buff := RNSPoly{}
			buff.FromUintPool(pool, r.Level())
			defer buff.Recycle(pool)

			rCpy.DivRoundByLastModulus(p0, pool, buff)
			rCpy = rCpy.AtLevel(rCpy.Level() - 1)

			for i := 1; i < nbRescales; i++ {

				if i == nbRescales-1 {
					rCpy.DivRoundByLastModulus(buff, pool, p1)
				} else {
					rCpy.DivRoundByLastModulus(buff, pool, buff)
				}

				rCpy = rCpy.AtLevel(rCpy.Level() - 1)
			}

		} else {
			r.DivRoundByLastModulus(p0, pool, p1)
		}
	}
}
